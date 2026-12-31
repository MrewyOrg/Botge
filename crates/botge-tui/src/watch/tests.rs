//! Loopback WebSocket and unit tests for `botge_tui::watch`.
#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  clippy::assertions_on_result_states,
  reason = "watch tests assert socket transitions and URL rules directly"
)]

use std::{
  sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
  },
  time::Duration,
};

use anyhow::Result;
use axum::{
  Router,
  extract::ws::{Message, WebSocketUpgrade},
  http::StatusCode,
  routing::{get, post},
};
use botge_client_core::catalog_sync::{
  WatchEventInput, WatchReducer, WatchStatus as CoreWatchStatus, watch_delay_secs,
};
use tokio::sync::{mpsc, watch};

use super::{INITIAL_BACKOFF, MAX_BACKOFF, WatchUpdate, run_watch_once, watch_loop, watch_ws_url};
use crate::api::BotgeClient;

#[test]
fn converts_ws_urls_and_caps_backoff() -> Result<(), &'static str> {
  assert_eq!(
    watch_ws_url("https://botge.example.com/")?.as_str(),
    "wss://botge.example.com/app/v1/catalog/ws"
  );
  assert_eq!(
    watch_ws_url("http://127.0.0.1:3080/prefix")?.as_str(),
    "ws://127.0.0.1:3080/prefix/app/v1/catalog/ws"
  );
  assert!(watch_ws_url("ftp://botge.example.com").is_err());
  assert!(watch_ws_url("not-a-url").is_err());

  assert_eq!(INITIAL_BACKOFF, Duration::from_secs(1));
  assert_eq!(MAX_BACKOFF, Duration::from_secs(30));
  assert_eq!(watch_delay_secs(1), 2);
  assert_eq!(watch_delay_secs(5), 30);
  Ok(())
}

async fn spawn_ws_server(
  frames: Vec<Message>,
  hold: bool,
) -> Result<(String, tokio::task::JoinHandle<()>)> {
  let app = Router::new()
    .route(
      "/app/v1/catalog/watch",
      post(|| async { r#"{"ticket":"t-ok"}"# }),
    )
    .route(
      "/app/v1/catalog/ws",
      get(move |upgrade: WebSocketUpgrade| {
        let frames = frames.clone();
        async move {
          upgrade.on_upgrade(move |mut socket| async move {
            let _first = socket.recv().await;
            for frame in frames {
              drop(socket.send(frame).await);
            }
            if hold {
              tokio::time::sleep(Duration::from_secs(5)).await;
            }
          })
        }
      }),
    );
  let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await?;
  let addr = listener.local_addr()?.to_string();
  let server = tokio::spawn(async move {
    drop(axum::serve(listener, app).await);
  });
  Ok((addr, server))
}

#[tokio::test]
async fn watches_live_catalog_changes_and_handles_backoff() -> Result<()> {
  let (addr, server) = spawn_ws_server(
    vec![
      Message::Text(r#"{"type":"watching"}"#.into()),
      Message::Ping(Vec::new().into()),
      Message::Text(r#"{"type":"changed"}"#.into()),
      Message::Text(r#"{"type":"error","message":"kicked"}"#.into()),
    ],
    false,
  )
  .await?;

  let client = BotgeClient::new(format!("http://{addr}"))?;
  let (tx, mut rx) = mpsc::unbounded_channel();
  let (_cancel_tx, mut cancel_rx) = watch::channel(false);
  let mut reducer = WatchReducer::new();

  let err = run_watch_once(
    &client,
    "tok",
    "111111111111111111",
    &tx,
    &mut cancel_rx,
    &mut reducer,
  )
  .await;
  assert_eq!(err, Err(WatchUpdate::Disconnected("kicked".to_owned())));
  let mut seen = Vec::new();
  while let Ok(item) = rx.try_recv() {
    seen.push(item);
  }
  assert!(seen.contains(&WatchUpdate::Connecting));
  assert!(seen.contains(&WatchUpdate::Live));
  assert!(seen.contains(&WatchUpdate::Changed));
  server.abort();

  // Pre-cancelled watch_loop returns immediately.
  let (pre_tx, mut pre_rx) = mpsc::unbounded_channel();
  let (_pc_tx, pc_rx) = watch::channel(true);
  watch_loop(
    client.clone(),
    "tok".to_owned(),
    "111111111111111111".to_owned(),
    pre_tx,
    pc_rx,
  )
  .await;
  assert!(pre_rx.try_recv().is_err());

  // Cancel during backoff exits cleanly after a disconnect (also covers false wakeup).
  let (bo_tx, mut bo_rx) = mpsc::unbounded_channel();
  let (bo_cancel_tx, bo_cancel_rx) = watch::channel(false);
  let bo_task = tokio::spawn(watch_loop(
    client,
    "tok".to_owned(),
    "111111111111111111".to_owned(),
    bo_tx,
    bo_cancel_rx,
  ));
  tokio::time::sleep(Duration::from_millis(60)).await;
  let _sent = bo_cancel_tx.send(false);
  tokio::time::sleep(Duration::from_millis(40)).await;
  let _sent = bo_cancel_tx.send(true);
  bo_task.await?;
  assert!(bo_rx.try_recv().is_ok());

  // Cancel while connected exits watch_loop with Ok(()).
  let (ok_addr, ok_server) =
    spawn_ws_server(vec![Message::Text(r#"{"type":"watching"}"#.into())], true).await?;
  let ok_client = BotgeClient::new(format!("http://{ok_addr}"))?;
  let (ok_tx, _ok_rx) = mpsc::unbounded_channel();
  let (ok_cancel_tx, ok_cancel_rx) = watch::channel(false);
  let ok_task = tokio::spawn(watch_loop(
    ok_client,
    "tok".to_owned(),
    "111111111111111111".to_owned(),
    ok_tx,
    ok_cancel_rx,
  ));
  tokio::time::sleep(Duration::from_millis(50)).await;
  let _sent = ok_cancel_tx.send(true);
  ok_task.await?;
  ok_server.abort();
  Ok(())
}

#[tokio::test]
async fn handles_cancel_invalid_json_close_and_expiry() -> Result<()> {
  let (idle_addr, idle_server) = spawn_ws_server(
    vec![
      Message::Text(r#"{"type":"watching"}"#.into()),
      Message::Binary(vec![1].into()),
      Message::Pong(Vec::new().into()),
    ],
    true,
  )
  .await?;
  let idle_client = BotgeClient::new(format!("http://{idle_addr}"))?;
  let (idle_tx, _idle_rx) = mpsc::unbounded_channel();
  let (idle_cancel_tx, mut idle_cancel_rx) = watch::channel(false);
  let canceller = tokio::spawn(async move {
    tokio::time::sleep(Duration::from_millis(50)).await;
    let _sent = idle_cancel_tx.send(true);
  });
  let mut idle_reducer = WatchReducer::new();
  assert!(
    run_watch_once(
      &idle_client,
      "tok",
      "111111111111111111",
      &idle_tx,
      &mut idle_cancel_rx,
      &mut idle_reducer,
    )
    .await
    .is_ok()
  );
  assert_eq!(idle_reducer.status(), CoreWatchStatus::Stopped);
  canceller.await?;
  idle_server.abort();

  for frame in [Message::Text("not-json".into()), Message::Close(None)] {
    let (addr, server) = spawn_ws_server(vec![frame], false).await?;
    let client = BotgeClient::new(format!("http://{addr}"))?;
    let (tx, _rx) = mpsc::unbounded_channel();
    let (_c_tx, mut c_rx) = watch::channel(false);
    let mut frame_reducer = WatchReducer::new();
    assert!(matches!(
      run_watch_once(
        &client,
        "tok",
        "111111111111111111",
        &tx,
        &mut c_rx,
        &mut frame_reducer,
      )
      .await,
      Err(WatchUpdate::Disconnected(_))
    ));
    server.abort();
  }

  let expired_app = Router::new().route(
    "/app/v1/catalog/watch",
    post(|| async {
      (
        StatusCode::UNAUTHORIZED,
        r#"{"message":"expired","code":"oauth_expired"}"#,
      )
    }),
  );
  let exp_listener = tokio::net::TcpListener::bind("127.0.0.1:0").await?;
  let exp_addr = exp_listener.local_addr()?;
  let exp_server = tokio::spawn(async move {
    drop(axum::serve(exp_listener, expired_app).await);
  });
  let exp_client = BotgeClient::new(format!("http://{exp_addr}"))?;
  let (exp_tx, mut exp_rx) = mpsc::unbounded_channel();
  let (_exp_cancel_tx, exp_cancel_rx) = watch::channel(false);
  watch_loop(
    exp_client,
    "tok".to_owned(),
    "111111111111111111".to_owned(),
    exp_tx,
    exp_cancel_rx,
  )
  .await;
  let mut exp_events = Vec::new();
  while let Ok(item) = exp_rx.try_recv() {
    exp_events.push(item);
  }
  assert!(exp_events.contains(&WatchUpdate::OAuthExpired));
  exp_server.abort();
  Ok(())
}

#[tokio::test]
async fn covers_remaining_watch_branches() -> Result<()> {
  let (idle_addr, idle_server) =
    spawn_ws_server(vec![Message::Text(r#"{"type":"watching"}"#.into())], true).await?;
  let client = BotgeClient::new(format!("http://{idle_addr}"))?;
  let (tx, _rx) = mpsc::unbounded_channel();
  let (cancel_tx, mut cancel_rx) = watch::channel(false);
  let notifier = tokio::spawn(async move {
    tokio::time::sleep(Duration::from_millis(20)).await;
    let _sent = cancel_tx.send(false);
    tokio::time::sleep(Duration::from_millis(20)).await;
    let _sent = cancel_tx.send(true);
  });
  let mut reducer = WatchReducer::new();
  assert!(
    run_watch_once(
      &client,
      "tok",
      "111111111111111111",
      &tx,
      &mut cancel_rx,
      &mut reducer,
    )
    .await
    .is_ok()
  );
  notifier.await?;
  idle_server.abort();
  Ok(())
}

#[tokio::test]
async fn forbidden_watch_ticket_stops_without_retrying() -> Result<()> {
  let forbidden_calls = Arc::new(AtomicUsize::new(0));
  let forbidden_calls_route = Arc::clone(&forbidden_calls);
  let forbidden_app = Router::new().route(
    "/app/v1/catalog/watch",
    post(move || {
      let calls = Arc::clone(&forbidden_calls_route);
      async move {
        calls.fetch_add(1, Ordering::SeqCst);
        (StatusCode::FORBIDDEN, r#"{"message":"Not in guild."}"#)
      }
    }),
  );
  let f_listener = tokio::net::TcpListener::bind("127.0.0.1:0").await?;
  let f_addr = f_listener.local_addr()?;
  let f_server = tokio::spawn(async move {
    drop(axum::serve(f_listener, forbidden_app).await);
  });
  let f_client = BotgeClient::new(format!("http://{f_addr}"))?;
  let (f_tx, mut f_rx) = mpsc::unbounded_channel();
  let (_f_cancel_tx, f_cancel_rx) = watch::channel(false);
  watch_loop(
    f_client,
    "tok".to_owned(),
    "111111111111111111".to_owned(),
    f_tx,
    f_cancel_rx,
  )
  .await;
  f_server.abort();
  assert_eq!(forbidden_calls.load(Ordering::SeqCst), 1);
  let mut f_events = Vec::new();
  while let Ok(item) = f_rx.try_recv() {
    f_events.push(item);
  }
  assert!(
    f_events
      .iter()
      .any(|ev| matches!(ev, WatchUpdate::Stopped(msg) if msg.contains("Not in guild")))
  );
  Ok(())
}

async fn spawn_reconnect_watch_server() -> Result<(String, tokio::task::JoinHandle<()>)> {
  let attempt_counter = Arc::new(AtomicUsize::new(0));
  let ticket_counter = Arc::clone(&attempt_counter);
  let reconnect_app = Router::new()
    .route(
      "/app/v1/catalog/watch",
      post(move || {
        let counter = Arc::clone(&ticket_counter);
        async move {
          let n = counter.fetch_add(1, Ordering::SeqCst);
          if n == 1 {
            axum::response::IntoResponse::into_response((
              StatusCode::SERVICE_UNAVAILABLE,
              r#"{"message":"busy"}"#,
            ))
          } else {
            axum::response::IntoResponse::into_response(r#"{"ticket":"t-ok"}"#)
          }
        }
      }),
    )
    .route(
      "/app/v1/catalog/ws",
      get(|upgrade: WebSocketUpgrade| async move {
        upgrade.on_upgrade(|mut socket| async move {
          let _first = socket.recv().await;
          drop(
            socket
              .send(Message::Text(r#"{"type":"watching"}"#.into()))
              .await,
          );
        })
      }),
    );
  let r_listener = tokio::net::TcpListener::bind("127.0.0.1:0").await?;
  let r_addr = r_listener.local_addr()?.to_string();
  let r_server = tokio::spawn(async move {
    drop(axum::serve(r_listener, reconnect_app).await);
  });
  Ok((r_addr, r_server))
}

#[tokio::test]
async fn watching_resets_backoff_and_triggers_catchup_refresh() -> Result<()> {
  let (r_addr, r_server) = spawn_reconnect_watch_server().await?;
  let r_client = BotgeClient::new(format!("http://{r_addr}"))?;
  let (r_tx, mut r_rx) = mpsc::unbounded_channel();
  let (_r_cancel_tx, mut r_cancel_rx) = watch::channel(false);
  let mut reducer = WatchReducer::new();

  // Attempt 0: connects, receives Watching (no Changed on initial connect), drops -> 1s delay.
  assert!(matches!(
    run_watch_once(
      &r_client,
      "tok",
      "111",
      &r_tx,
      &mut r_cancel_rx,
      &mut reducer
    )
    .await,
    Err(WatchUpdate::Disconnected(_))
  ));
  assert_eq!(
    reducer.status(),
    CoreWatchStatus::Disconnected {
      attempt: 0,
      delay_ms: 1000
    }
  );
  assert!(reducer.connected_before());

  // RetryTimerFired + Attempt 1 (503 ticket error): increments attempt to 1 -> 2s delay.
  drop(reducer.step(WatchEventInput::RetryTimerFired));
  assert!(matches!(
    run_watch_once(
      &r_client,
      "tok",
      "111",
      &r_tx,
      &mut r_cancel_rx,
      &mut reducer
    )
    .await,
    Err(WatchUpdate::Disconnected(_))
  ));
  assert_eq!(
    reducer.status(),
    CoreWatchStatus::Disconnected {
      attempt: 1,
      delay_ms: 2000
    }
  );
  while r_rx.try_recv().is_ok() {}

  // RetryTimerFired + Attempt 2: reconnect Watching triggers catch-up Changed and resets
  // reconnect_attempt to 0 so the subsequent drop schedules 1s (1000ms), not 4s.
  drop(reducer.step(WatchEventInput::RetryTimerFired));
  assert!(matches!(
    run_watch_once(
      &r_client,
      "tok",
      "111",
      &r_tx,
      &mut r_cancel_rx,
      &mut reducer
    )
    .await,
    Err(WatchUpdate::Disconnected(_))
  ));
  assert_eq!(reducer.reconnect_attempt(), 1);
  assert_eq!(
    reducer.status(),
    CoreWatchStatus::Disconnected {
      attempt: 0,
      delay_ms: 1000
    }
  );
  let mut reconnected_events = Vec::new();
  while let Ok(item) = r_rx.try_recv() {
    reconnected_events.push(item);
  }
  assert!(reconnected_events.contains(&WatchUpdate::Live));
  assert!(reconnected_events.contains(&WatchUpdate::Changed));
  r_server.abort();
  Ok(())
}

#[tokio::test]
async fn ignores_premature_changed_and_handles_rejected_ws_upgrade() -> Result<()> {
  let (early_addr, early_server) =
    spawn_ws_server(vec![Message::Text(r#"{"type":"changed"}"#.into())], false).await?;
  let early_client = BotgeClient::new(format!("http://{early_addr}"))?;
  let (early_tx, mut early_rx) = mpsc::unbounded_channel();
  let (_c_tx, mut c_rx) = watch::channel(false);
  let mut early_reducer = WatchReducer::new();
  assert!(matches!(
    run_watch_once(
      &early_client,
      "tok",
      "111",
      &early_tx,
      &mut c_rx,
      &mut early_reducer
    )
    .await,
    Err(WatchUpdate::Disconnected(_))
  ));
  let mut early_seen = Vec::new();
  while let Ok(item) = early_rx.try_recv() {
    early_seen.push(item);
  }
  assert!(!early_seen.contains(&WatchUpdate::Changed));
  early_server.abort();

  let no_ws_app = Router::new().route(
    "/app/v1/catalog/watch",
    post(|| async { r#"{"ticket":"t-ok"}"# }),
  );
  let no_ws_listener = tokio::net::TcpListener::bind("127.0.0.1:0").await?;
  let no_ws_addr = no_ws_listener.local_addr()?;
  let no_ws_server = tokio::spawn(async move {
    drop(axum::serve(no_ws_listener, no_ws_app).await);
  });
  let no_ws_client = BotgeClient::new(format!("http://{no_ws_addr}"))?;
  let (no_ws_tx, _no_ws_rx) = mpsc::unbounded_channel();
  let mut no_ws_reducer = WatchReducer::new();
  assert!(matches!(
    run_watch_once(
      &no_ws_client,
      "tok",
      "111",
      &no_ws_tx,
      &mut c_rx,
      &mut no_ws_reducer
    )
    .await,
    Err(WatchUpdate::Disconnected(_))
  ));
  no_ws_server.abort();
  Ok(())
}
