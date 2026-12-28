//! Live catalog watch WebSocket client for `/app/v1/catalog/ws`.

use std::time::Duration;

use futures_util::{SinkExt as _, StreamExt as _};
use tokio::sync::{mpsc, watch};
use tokio_tungstenite::{connect_async, tungstenite::Message};
use url::Url;

use crate::{
  api::BotgeClient,
  wire::{WatchCommand, WatchEvent},
};

/// Initial delay before reconnecting after a dropped watch connection.
pub const INITIAL_BACKOFF: Duration = Duration::from_secs(1);
/// Maximum reconnect delay between watch attempts.
pub const MAX_BACKOFF: Duration = Duration::from_secs(30);

/// Connection updates emitted by the catalog watcher loop.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WatchUpdate {
  /// Attempting to connect or reconnect.
  Connecting,
  /// Connected and ticket accepted by the server.
  Live,
  /// Server reported that the guild catalog may have changed.
  Changed,
  /// Stream disconnected or refused; will retry after backoff.
  Disconnected(String),
  /// Watch ticket request failed with `oauth_expired`.
  OAuthExpired,
}

/// Converts an `http(s)` Botge base URL into the `/app/v1/catalog/ws` WebSocket URL.
///
/// # Errors
///
/// Returns an error if the base URL is malformed or uses an unsupported scheme.
pub fn watch_ws_url(api_base_url: &str) -> Result<Url, &'static str> {
  let mut url = Url::parse(api_base_url).map_err(|_err| "Invalid Botge API base URL.")?;
  let scheme = match url.scheme() {
    "https" => "wss",
    "http" => "ws",
    _ => return Err("Unsupported URL scheme for catalog watch."),
  };
  url
    .set_scheme(scheme)
    .map_err(|()| "Could not set WebSocket scheme.")?;
  let trimmed = url.path().trim_end_matches('/');
  url.set_path(&format!("{trimmed}/app/v1/catalog/ws"));
  url.set_query(None);
  url.set_fragment(None);
  Ok(url)
}

/// Computes the next bounded exponential backoff delay.
#[must_use]
pub fn next_backoff(current: Duration, max: Duration) -> Duration {
  current.saturating_mul(2).min(max)
}

impl WatchUpdate {
  /// Wraps any displayable error into [`Self::Disconnected`].
  fn disconnected(err: impl std::fmt::Display) -> Self {
    Self::Disconnected(err.to_string())
  }
}

/// Runs a single watch session after fetching a one-use ticket.
///
/// Returns `Ok(())` when cancelled cleanly, or `Err(WatchUpdate)` to report why it stopped.
///
/// # Errors
///
/// Returns [`WatchUpdate::OAuthExpired`] if the ticket request reports an expired token, or
/// [`WatchUpdate::Disconnected`] for connection, protocol, or server errors.
pub async fn run_watch_once(
  client: &BotgeClient,
  token: &str,
  guild_id: &str,
  updates: &mpsc::UnboundedSender<WatchUpdate>,
  cancel: &mut watch::Receiver<bool>,
) -> Result<(), WatchUpdate> {
  drop(updates.send(WatchUpdate::Connecting));
  let ticket = client.watch_ticket(token, guild_id).await.map_err(|err| {
    if err.is_oauth_expired() {
      WatchUpdate::OAuthExpired
    } else {
      WatchUpdate::disconnected(err)
    }
  })?;
  let ws_url = watch_ws_url(client.base_url()).map_err(WatchUpdate::disconnected)?;
  let (mut stream, _response) = connect_async(ws_url.as_str())
    .await
    .map_err(WatchUpdate::disconnected)?;

  let text = serde_json::to_string(&WatchCommand::Watch {
    ticket: ticket.ticket,
  })
  .map_err(WatchUpdate::disconnected)?;
  stream
    .send(Message::Text(text.into()))
    .await
    .map_err(WatchUpdate::disconnected)?;

  loop {
    tokio::select! {
      _ = cancel.changed() => {
        if *cancel.borrow() {
          drop(stream.close(None).await);
          return Ok(());
        }
      }
      incoming = stream.next() => {
        match incoming {
          Some(Ok(Message::Text(body))) => match serde_json::from_str::<WatchEvent>(&body) {
            Ok(WatchEvent::Watching) => drop(updates.send(WatchUpdate::Live)),
            Ok(WatchEvent::Changed) => drop(updates.send(WatchUpdate::Changed)),
            Ok(WatchEvent::Error { message }) => {
              return Err(WatchUpdate::Disconnected(message));
            }
            Err(err) => return Err(WatchUpdate::disconnected(err)),
          },
          Some(Ok(Message::Ping(payload))) => {
            drop(stream.send(Message::Pong(payload)).await);
          }
          Some(Ok(Message::Pong(_) | Message::Binary(_) | Message::Frame(_))) => {}
          Some(Ok(Message::Close(_))) | None => {
            return Err(WatchUpdate::Disconnected("Watch socket closed.".to_owned()));
          }
          Some(Err(err)) => return Err(WatchUpdate::disconnected(err)),
        }
      }
    }
  }
}

/// Continuously watches a guild catalog with bounded exponential reconnect backoff.
pub async fn watch_loop(
  client: BotgeClient,
  token: String,
  guild_id: String,
  updates: mpsc::UnboundedSender<WatchUpdate>,
  mut cancel: watch::Receiver<bool>,
) {
  let mut backoff = INITIAL_BACKOFF;
  loop {
    if *cancel.borrow() {
      return;
    }
    match run_watch_once(&client, &token, &guild_id, &updates, &mut cancel).await {
      Ok(()) => return,
      Err(WatchUpdate::OAuthExpired) => {
        drop(updates.send(WatchUpdate::OAuthExpired));
        return;
      }
      Err(other) => {
        drop(updates.send(other));
      }
    }
    tokio::select! {
      () = tokio::time::sleep(backoff) => {}
      _ = cancel.changed() => {
        if *cancel.borrow() {
          return;
        }
      }
    }
    backoff = next_backoff(backoff, MAX_BACKOFF);
  }
}

#[cfg(test)]
mod tests;
