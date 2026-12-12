//! Guessing game routes: ticket issue, the room connection, and round images.
//!
//! A browser cannot attach a bearer token to a WebSocket or an image request. The join
//! route therefore authorizes the caller as every other route does and returns a one-use
//! ticket, which the connection presents in its first message. Round images are addressed
//! by a random token that changes every round. Under the Discord proxy every route needs its
//! signature; under `/app/v1`, where apps can send a bearer, images also need a seated player.

use std::{sync::Arc, time::Duration};

use axum::{
  Json,
  extract::{
    Path, State,
    ws::{Message, WebSocketUpgrade},
  },
  http::{HeaderMap, StatusCode, header},
  response::{IntoResponse as _, Response},
};
use serde::Deserialize;
use tokio::time::Instant;

use super::{
  Activity, ApiError, GuildAccess,
  socket::{self, Connection, JOIN_DEADLINE, Liveness},
};
use botge_app::{
  Application,
  game::{GameTicket, Guess, Seat, Snapshot},
};

/// The largest message a player may send; guesses are short.
const MAX_MESSAGE_BYTES: usize = 1024;
/// The longest guess checked against the answer.
const MAX_GUESS_BYTES: usize = 200;
/// Guesses arriving faster than this are ignored.
const GUESS_INTERVAL: Duration = Duration::from_millis(200);

/// The guild and Activity instance a player wants to join.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(super) struct JoinGame {
  guild_id: String,
  instance_id: String,
}

/// Messages a player sends over the room connection.
#[derive(Deserialize)]
#[serde(tag = "type", rename_all = "lowercase", deny_unknown_fields)]
enum Command {
  Join { ticket: String },
  Start,
  Guess { text: String },
}

/// Issues a one-use ticket for the caller's room after verifying guild membership.
///
/// # Errors
///
/// Returns proxy, input, admission, or membership errors, and 409 while too many tickets
/// are waiting for a connection.
pub(super) async fn join<A: GuildAccess>(
  State(state): State<Arc<Activity<A>>>,
  headers: HeaderMap,
  Json(request): Json<JoinGame>,
) -> Result<Json<GameTicket>, ApiError> {
  let (guild, credential, _permit) = state.validate(&headers, &request.guild_id)?;
  Ok(Json(
    state
      .application
      .join_game(&state.access, guild, &credential, &request.instance_id)
      .await?,
  ))
}

/// Upgrades a signed proxy request to a room connection.
///
/// The connection holds one of the shared socket slots until it closes. Its first message
/// must present a ticket from [`join`] within [`JOIN_DEADLINE`].
///
/// # Errors
///
/// Returns 503 when every socket slot is in use.
pub(super) async fn connect<A: GuildAccess>(
  State(state): State<Arc<Activity<A>>>,
  upgrade: WebSocketUpgrade,
) -> Result<Response, ApiError> {
  socket::upgrade(
    &state,
    upgrade,
    MAX_MESSAGE_BYTES,
    |socket, application| async move { session(socket, &application).await },
  )
}

/// Serves the image of a round that is still on screen to the Discord Activity.
///
/// # Errors
///
/// Returns 404 for an unknown or finished round. Behind the proxy signature, the unguessable
/// token is the only credential, so the image loads in a plain browser image request.
pub(super) async fn image<A: GuildAccess>(
  State(state): State<Arc<Activity<A>>>,
  Path(token): Path<String>,
) -> Result<Response, ApiError> {
  let image = state
    .application
    .game_image(&token)
    .ok_or(ApiError::new(StatusCode::NOT_FOUND, "This round is over."))?;
  Ok(image_response(image.filename, image.bytes.clone()))
}

/// Serves the image of a round that is still on screen to one of its players, for native apps.
///
/// Unlike the Activity, an app sends its bearer token with image requests, so `/app/v1` refuses
/// a request without it or from someone who does not play in the round's room.
///
/// # Errors
///
/// Returns credential and admission errors, and 404 for an unknown or finished round or a caller
/// who is not one of its players.
pub(super) async fn player_image<A: GuildAccess>(
  State(state): State<Arc<Activity<A>>>,
  headers: HeaderMap,
  Path(token): Path<String>,
) -> Result<Response, ApiError> {
  let (credential, _permit) = state.authorize(&headers)?;
  let image = state
    .application
    .player_game_image(&state.access, &credential, &token)
    .await?;
  Ok(image_response(image.filename, image.bytes.clone()))
}

/// The response body and headers for one round image.
fn image_response(filename: &str, bytes: Vec<u8>) -> Response {
  (
    [
      (header::CONTENT_TYPE, content_type(filename)),
      (header::X_CONTENT_TYPE_OPTIONS, "nosniff"),
    ],
    bytes,
  )
    .into_response()
}

/// Maps a round image's filename to the media type its bytes were recognized as.
fn content_type(filename: &str) -> &'static str {
  match filename {
    "emote.gif" => "image/gif",
    "emote.jpg" => "image/jpeg",
    "emote.webp" => "image/webp",
    _ => "image/png",
  }
}

/// Runs one player's connection until either side closes it or the player goes silent.
///
/// Silence follows [`Liveness`]. Dropping the seat at the end frees the player's place and
/// closes an empty room.
async fn session(mut socket: impl Connection, application: &Arc<Application>) {
  let Some(seat) = admit(&mut socket, application).await else {
    drop(socket.deliver(text(&error_message(JOIN_REFUSAL))).await);
    return;
  };
  let mut changes = seat.changes();
  let mut ping = socket::pings();
  let mut last_guess: Option<Instant> = None;
  let mut liveness = Liveness::new();
  if send_state(&mut socket, &seat).await.is_err() {
    return;
  }
  loop {
    tokio::select! {
      update = changes.changed() => {
        if update.is_err() || send_state(&mut socket, &seat).await.is_err() {
          break;
        }
      }
      _ = ping.tick() => {
        if liveness.silent() {
          break;
        }
        if socket.deliver(Message::Ping(Vec::new().into())).await.is_err() {
          break;
        }
      }
      message = socket.receive() => {
        let Some(Ok(message)) = message else { break };
        liveness.heard(matches!(message, Message::Pong(_)));
        let Message::Text(body) = message else {
          if matches!(message, Message::Close(_)) {
            break;
          }
          continue;
        };
        let Ok(command) = serde_json::from_str::<Command>(&body) else { break };
        if !obey(&mut socket, &seat, command, &mut last_guess).await {
          break;
        }
      }
    }
  }
}

/// Waits for the first message and redeems its ticket.
async fn admit(socket: &mut impl Connection, application: &Arc<Application>) -> Option<Seat> {
  let message = tokio::time::timeout(JOIN_DEADLINE, socket.receive())
    .await
    .ok()??
    .ok()?;
  let Message::Text(body) = message else {
    return None;
  };
  let Ok(Command::Join { ticket }) = serde_json::from_str(&body) else {
    return None;
  };
  application.take_seat(&ticket)
}

/// Applies one command and reports whether the connection should stay open.
async fn obey(
  socket: &mut impl Connection,
  seat: &Seat,
  command: Command,
  last_guess: &mut Option<Instant>,
) -> bool {
  match command {
    Command::Join { .. } => false,
    Command::Start => {
      // A match that is already running keeps going; the snapshot shows its state.
      let _started = seat.start();
      true
    }
    Command::Guess { text: guess } => {
      let now = Instant::now();
      if guess.len() > MAX_GUESS_BYTES
        || last_guess.is_some_and(|last| now.duration_since(last) < GUESS_INTERVAL)
      {
        return true;
      }
      *last_guess = Some(now);
      seat.guess(&guess) != Guess::Wrong || socket.deliver(text(&wrong_message())).await.is_ok()
    }
  }
}

/// Sends the room as it is now.
///
/// # Errors
///
/// Returns an error once the connection is closed.
async fn send_state(socket: &mut impl Connection, seat: &Seat) -> Result<(), axum::Error> {
  socket.deliver(text(&state_message(&seat.snapshot()))).await
}

fn text(value: &serde_json::Value) -> Message {
  Message::Text(value.to_string().into())
}

/// Shown when the first message does not redeem a ticket.
pub(super) const JOIN_REFUSAL: &str = "Could not join the game. Reopen it to try again.";

/// The room snapshot sent to every connected player.
#[must_use]
pub(super) fn state_message(snapshot: &Snapshot) -> serde_json::Value {
  serde_json::json!({"type": "state", "state": snapshot})
}

/// Tells the guessing player that the open round rejected their guess.
#[must_use]
pub(super) fn wrong_message() -> serde_json::Value {
  serde_json::json!({"type": "wrong"})
}

/// A room failure. `message` is the text the client shows.
#[must_use]
pub(super) fn error_message(message: &str) -> serde_json::Value {
  serde_json::json!({"type": "error", "message": message})
}

#[cfg(test)]
mod tests;
