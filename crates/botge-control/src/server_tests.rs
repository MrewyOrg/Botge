//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use std::assert_matches;

use anyhow::Result;
use tempfile::tempdir;
use tokio::io::{AsyncReadExt as _, AsyncWriteExt as _, duplex};

use super::{handle_stream, handle_unix_stream, lock_mode_for};
use crate::{
  DeployService, InstanceName, LogService,
  compose::{
    ControlEngine, PeerInfo,
    tests::{MockEnv, MockRunner, assert_err_contains},
  },
  config::InstanceConfig,
  lock::{ControlLock, LockMode, LockOutcome},
  protocol::{Operation, PROTOCOL_VERSION, Request, ResultStatus, ServerMessage},
};

#[test]
fn lock_mode_matches_operation_mutability() {
  assert_eq!(lock_mode_for(&Operation::Status), LockMode::Shared);
  assert_eq!(
    lock_mode_for(&Operation::Logs {
      service: LogService::Botge,
      lines: None,
    }),
    LockMode::Shared
  );
  assert_eq!(lock_mode_for(&Operation::Up), LockMode::Exclusive);
  assert_eq!(lock_mode_for(&Operation::Stop), LockMode::Exclusive);
  assert_eq!(
    lock_mode_for(&Operation::Deploy {
      service: DeployService::Botge,
      digest: None,
    }),
    LockMode::Exclusive
  );
  assert_eq!(
    lock_mode_for(&Operation::Rollback {
      service: DeployService::Botge,
      digest: None,
    }),
    LockMode::Exclusive
  );
  assert_eq!(lock_mode_for(&Operation::Prune), LockMode::Exclusive);
}

#[tokio::test]
async fn handle_stream_handles_denied_busy_and_shared_requests() -> Result<()> {
  let dir = tempdir()?;
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.app_dir = dir.path().to_path_buf();
  cfg.home_dir = dir.path().to_path_buf();
  cfg.lock_path = dir.path().join("control.lock");

  let runner = MockRunner::default();
  let engine = ControlEngine::new(cfg.clone(), runner.clone(), MockEnv { now: 10 });

  // Malformed request -> Denied.
  let (mut client, server) = duplex(1024);
  client.write_all(b"{bad}\n").await?;
  client.shutdown().await?;
  handle_stream(server, PeerInfo::default(), &engine).await?;
  let mut response = String::new();
  client.read_to_string(&mut response).await?;
  let msg: ServerMessage = serde_json::from_str(response.trim())?;
  assert_matches!(
    msg,
    ServerMessage::Result {
      status: ResultStatus::Denied,
      ..
    }
  );

  // Held exclusive lock -> Busy.
  let held = ControlLock::try_acquire(&cfg.lock_path, LockMode::Exclusive)?;
  assert_matches!(held, LockOutcome::Acquired(_));
  let (mut client, server) = duplex(1024);
  let req = serde_json::to_string(&Request {
    v: PROTOCOL_VERSION,
    op: Operation::Up,
  })?;
  client.write_all(format!("{req}\n").as_bytes()).await?;
  handle_stream(server, PeerInfo::default(), &engine).await?;
  let mut busy_resp = String::new();
  client.read_to_string(&mut busy_resp).await?;
  let busy_msg: ServerMessage = serde_json::from_str(busy_resp.trim())?;
  assert_matches!(
    busy_msg,
    ServerMessage::Result {
      status: ResultStatus::Busy,
      ..
    }
  );
  drop(held);

  // Concurrent shared lock allows Status.
  let mut shared_cfg = cfg;
  shared_cfg.lock_path = dir.path().join("shared.lock");
  let shared_engine = ControlEngine::new(shared_cfg.clone(), runner.clone(), MockEnv { now: 10 });
  let shared_held = ControlLock::try_acquire(&shared_cfg.lock_path, LockMode::Shared)?;
  assert_matches!(shared_held, LockOutcome::Acquired(_));
  runner.push_ok("[]");
  let (mut client, server) = duplex(4096);
  let status_req = serde_json::to_string(&Request {
    v: PROTOCOL_VERSION,
    op: Operation::Status,
  })?;
  client
    .write_all(format!("{status_req}\n").as_bytes())
    .await?;
  handle_stream(server, PeerInfo::default(), &shared_engine).await?;
  let mut ok_resp = String::new();
  client.read_to_string(&mut ok_resp).await?;
  let ok_msg: ServerMessage = serde_json::from_str(ok_resp.trim())?;
  assert_matches!(
    ok_msg,
    ServerMessage::Result {
      status: ResultStatus::Ok,
      ..
    }
  );

  // Invalid lock path (directory) returns ResultStatus::Error.
  let mut bad_lock_cfg = shared_cfg;
  bad_lock_cfg.lock_path = dir.path().to_path_buf();
  let bad_engine = ControlEngine::new(bad_lock_cfg, runner.clone(), MockEnv { now: 10 });
  let (mut client, server) = duplex(1024);
  client
    .write_all(format!("{status_req}\n").as_bytes())
    .await?;
  handle_stream(server, PeerInfo::default(), &bad_engine).await?;
  let mut err_resp = String::new();
  client.read_to_string(&mut err_resp).await?;
  let err_msg: ServerMessage = serde_json::from_str(err_resp.trim())?;
  assert_matches!(
    &err_msg,
    ServerMessage::Result {
      status: ResultStatus::Error,
      message,
      ..
    } if !message.is_empty()
  );
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn handle_unix_stream_extracts_peer_credentials_and_serves_status() -> Result<()> {
  let dir = tempdir()?;
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.app_dir = dir.path().to_path_buf();
  cfg.home_dir = dir.path().to_path_buf();
  cfg.lock_path = dir.path().join("unix.lock");

  let runner = MockRunner::default();
  runner.push_ok("[]");
  let engine = ControlEngine::new(cfg, runner.clone(), MockEnv { now: 10 });
  let (mut client, server) = tokio::net::UnixStream::pair()?;
  let status_req = serde_json::to_string(&Request {
    v: PROTOCOL_VERSION,
    op: Operation::Status,
  })?;
  client
    .write_all(format!("{status_req}\n").as_bytes())
    .await?;
  client.shutdown().await?;
  handle_unix_stream(server, &engine).await?;
  let mut reply = String::new();
  client.read_to_string(&mut reply).await?;
  let msg: ServerMessage = serde_json::from_str(reply.trim())?;
  assert_matches!(
    msg,
    ServerMessage::Result {
      status: ResultStatus::Ok,
      ..
    }
  );
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn handle_stream_propagates_write_errors_on_closed_client() -> Result<()> {
  let dir = tempdir()?;
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.app_dir = dir.path().join("app");
  cfg.lock_path = dir.path().to_path_buf();
  let bad_engine = ControlEngine::new(cfg, MockRunner::default(), MockEnv { now: 10 });
  let status_req = serde_json::to_string(&Request {
    v: PROTOCOL_VERSION,
    op: Operation::Status,
  })?;

  let (mut client, server) = duplex(1024);
  client.write_all(b"not-json\n").await?;
  drop(client);
  assert_err_contains(
    handle_stream(server, PeerInfo::default(), &bad_engine).await,
    "pipe",
  );

  let (mut client, server) = duplex(1024);
  client
    .write_all(format!("{status_req}\n").as_bytes())
    .await?;
  drop(client);
  assert_err_contains(
    handle_stream(server, PeerInfo::default(), &bad_engine).await,
    "pipe",
  );
  Ok(())
}
