//! Live catalog watch WebSocket client for `/app/v1/catalog/ws`.

use std::time::Duration;

use botge_client_core::catalog_sync::{
  MAX_WATCH_DELAY_SECS, WATCH_DELAYS_MS, WatchEffect, WatchEventInput, WatchReducer,
  WatchStatus as CoreWatchStatus,
};
use futures_util::{SinkExt as _, StreamExt as _};
use tokio::sync::{mpsc, watch};
use tokio_tungstenite::{connect_async, tungstenite::Message};
use url::Url;

use crate::{
  api::{ApiError, BotgeClient},
  wire::{WatchCommand, WatchEvent},
};

/// Initial delay before reconnecting after a dropped watch connection.
pub const INITIAL_BACKOFF: Duration = Duration::from_millis(WATCH_DELAYS_MS[0]);
/// Maximum reconnect delay between watch attempts.
pub const MAX_BACKOFF: Duration = Duration::from_secs(MAX_WATCH_DELAY_SECS);

/// Connection updates emitted by the catalog watcher loop.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WatchUpdate {
  /// Attempting to connect or reconnect.
  Connecting,
  /// Connected and ticket accepted by the server.
  Live,
  /// Server reported that the guild catalog may have changed, or catch-up refresh is needed.
  Changed,
  /// Stream disconnected or refused; will retry after backoff.
  Disconnected(String),
  /// Watch stopped permanently without retry (for example `403 Forbidden`).
  Stopped(String),
  /// Watch ticket request failed with `oauth_expired`.
  OAuthExpired,
}

/// Converts an `http(s)` Botge base URL into the `/app/v1/catalog/ws` WebSocket URL.
///
/// # Errors
///
/// Returns an error if the base URL is malformed or uses an unsupported scheme.
pub fn watch_ws_url(api_base_url: &str) -> Result<Url, &'static str> {
  let ws_str = botge_client_core::catalog_sync::watch_ws_url(api_base_url)?;
  Url::parse(&ws_str).map_err(|_err| "Invalid Botge API base URL.")
}

impl WatchUpdate {
  /// Wraps any displayable error into [`Self::Disconnected`].
  fn disconnected(err: impl std::fmt::Display) -> Self {
    Self::Disconnected(err.to_string())
  }
}

type WsStream =
  tokio_tungstenite::WebSocketStream<tokio_tungstenite::MaybeTlsStream<tokio::net::TcpStream>>;

/// Records a socket-level disconnection in `reducer` and returns `update`.
fn socket_fail(reducer: &mut WatchReducer, update: WatchUpdate) -> WatchUpdate {
  drop(reducer.step(WatchEventInput::SocketClosed));
  update
}

/// Fetches a ticket, opens the watch WebSocket, and sends the initial `watch` command.
///
/// # Errors
///
/// Returns [`WatchUpdate::OAuthExpired`] on expired auth, [`WatchUpdate::Stopped`] on
/// `403 Forbidden`, or [`WatchUpdate::Disconnected`] on transient ticket, URL, or socket errors.
async fn open_and_handshake(
  client: &BotgeClient,
  token: &str,
  guild_id: &str,
  reducer: &mut WatchReducer,
) -> Result<WsStream, WatchUpdate> {
  let ticket = match client.watch_ticket(token, guild_id).await {
    Ok(ticket) => ticket,
    Err(err) => {
      if err.is_oauth_expired() {
        drop(reducer.step(WatchEventInput::TicketRejectedAuth));
        return Err(WatchUpdate::OAuthExpired);
      }
      if matches!(err, ApiError::Forbidden(_)) {
        drop(reducer.step(WatchEventInput::TicketRejectedAuth));
        return Err(WatchUpdate::Stopped(err.to_string()));
      }
      drop(reducer.step(WatchEventInput::TicketTransientError));
      return Err(WatchUpdate::disconnected(err));
    }
  };
  drop(reducer.step(WatchEventInput::TicketIssued {
    ticket: ticket.ticket,
  }));

  let ws_url = watch_ws_url(client.base_url()).map_err(WatchUpdate::disconnected)?;
  let (mut stream, _response) = connect_async(ws_url.as_str())
    .await
    .map_err(WatchUpdate::disconnected)?;

  let open = reducer.step(WatchEventInput::SocketOpen);
  for effect in open.effects {
    if let WatchEffect::SendWatch { ticket } = effect {
      let text = serde_json::to_string(&WatchCommand::Watch { ticket })
        .map_err(WatchUpdate::disconnected)?;
      stream
        .send(Message::Text(text.into()))
        .await
        .map_err(WatchUpdate::disconnected)?;
    }
  }
  Ok(stream)
}

/// Runs a single watch session driven by `reducer` after fetching a one-use ticket.
///
/// Returns `Ok(())` when cancelled cleanly, or `Err(WatchUpdate)` to report why it stopped or
/// disconnected.
///
/// # Errors
///
/// Returns [`WatchUpdate::OAuthExpired`] if the ticket request reports an expired token,
/// [`WatchUpdate::Stopped`] if the ticket request is rejected with `403 Forbidden`, or
/// [`WatchUpdate::Disconnected`] for transient connection, protocol, or server errors.
pub async fn run_watch_once(
  client: &BotgeClient,
  token: &str,
  guild_id: &str,
  updates: &mpsc::UnboundedSender<WatchUpdate>,
  cancel: &mut watch::Receiver<bool>,
  reducer: &mut WatchReducer,
) -> Result<(), WatchUpdate> {
  if reducer.status() == CoreWatchStatus::Idle {
    drop(reducer.step(WatchEventInput::Start));
  }
  drop(updates.send(WatchUpdate::Connecting));

  let mut stream = match open_and_handshake(client, token, guild_id, reducer).await {
    Ok(stream) => stream,
    Err(err) => {
      if reducer.status() == CoreWatchStatus::Connecting {
        return Err(socket_fail(reducer, err));
      }
      return Err(err);
    }
  };

  loop {
    tokio::select! {
      _ = cancel.changed() => {
        if *cancel.borrow() {
          drop(reducer.step(WatchEventInput::Stop));
          drop(stream.close(None).await);
          return Ok(());
        }
      }
      incoming = stream.next() => {
        match incoming {
          Some(Ok(Message::Text(body))) => match serde_json::from_str::<WatchEvent>(&body) {
            Ok(WatchEvent::Watching) => {
              let trans = reducer.step(WatchEventInput::Frame(WatchEvent::Watching));
              drop(updates.send(WatchUpdate::Live));
              if trans.effects.contains(&WatchEffect::RefreshCatalog) {
                drop(updates.send(WatchUpdate::Changed));
              }
            }
            Ok(WatchEvent::Changed) => {
              let trans = reducer.step(WatchEventInput::Frame(WatchEvent::Changed));
              if trans.effects.contains(&WatchEffect::RefreshCatalog) {
                drop(updates.send(WatchUpdate::Changed));
              }
            }
            Ok(WatchEvent::Error { message }) => {
              drop(reducer.step(WatchEventInput::Frame(WatchEvent::Error {
                message: message.clone(),
              })));
              drop(stream.close(None).await);
              return Err(WatchUpdate::Disconnected(message));
            }
            Err(err) => {
              drop(reducer.step(WatchEventInput::MalformedFrame));
              drop(stream.close(None).await);
              return Err(WatchUpdate::disconnected(err));
            }
          },
          Some(Ok(Message::Ping(payload))) => {
            drop(stream.send(Message::Pong(payload)).await);
          }
          Some(Ok(Message::Pong(_) | Message::Binary(_) | Message::Frame(_))) => {}
          Some(Ok(Message::Close(_))) | None => {
            return Err(socket_fail(reducer, WatchUpdate::Disconnected("Watch socket closed.".to_owned())));
          }
          Some(Err(err)) => {
            return Err(socket_fail(reducer, WatchUpdate::disconnected(err)));
          }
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
  let mut reducer = WatchReducer::new();
  loop {
    if *cancel.borrow() {
      drop(reducer.step(WatchEventInput::Stop));
      return;
    }
    if reducer.status() == CoreWatchStatus::Idle {
      drop(reducer.step(WatchEventInput::Start));
    }
    let delay_ms = match run_watch_once(
      &client,
      &token,
      &guild_id,
      &updates,
      &mut cancel,
      &mut reducer,
    )
    .await
    {
      Ok(()) => return,
      Err(err) => {
        drop(updates.send(err));
        match reducer.status() {
          CoreWatchStatus::Disconnected { delay_ms, .. } => delay_ms,
          CoreWatchStatus::Stopped
          | CoreWatchStatus::Idle
          | CoreWatchStatus::Connecting
          | CoreWatchStatus::Live => return,
        }
      }
    };
    let backoff = Duration::from_millis(delay_ms);
    tokio::select! {
      () = tokio::time::sleep(backoff) => {}
      _ = cancel.changed() => {
        if *cancel.borrow() {
          drop(reducer.step(WatchEventInput::Stop));
          return;
        }
      }
    }
    drop(reducer.step(WatchEventInput::RetryTimerFired));
  }
}

#[cfg(test)]
mod tests;
