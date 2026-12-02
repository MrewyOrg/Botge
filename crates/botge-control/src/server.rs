//! Systemd socket-activated (`Accept=yes`) NDJSON control server.

use std::time::Duration;

use anyhow::Result;
use tokio::{
  io::{AsyncRead, AsyncWrite, BufReader},
  net::UnixStream,
};

use crate::{
  compose::{ControlEngine, PeerInfo},
  lock::{ControlLock, LockMode, LockOutcome},
  protocol::{Operation, ResultStatus, ServerMessage, read_request, write_message},
  runner::{CommandRunner, SysEnv},
};

/// Maximum time allowed for a client to send a single request line after connecting.
pub const REQUEST_READ_TIMEOUT: Duration = Duration::from_secs(10);

/// Returns the advisory lock mode required for `op`.
#[must_use]
pub const fn lock_mode_for(op: &Operation) -> LockMode {
  match op {
    Operation::Status | Operation::Logs { .. } => LockMode::Shared,
    Operation::Up
    | Operation::Stop
    | Operation::Deploy { .. }
    | Operation::Rollback { .. }
    | Operation::Prune => LockMode::Exclusive,
  }
}

/// Serves one accepted control stream, enforcing request validation and `flock` isolation.
///
/// # Errors
///
/// Returns an error if writing the terminal NDJSON response to `stream` fails.
pub async fn handle_stream<S, R, E>(
  stream: S,
  peer: PeerInfo,
  engine: &ControlEngine<R, E>,
) -> Result<()>
where
  S: AsyncRead + AsyncWrite + Unpin + Send,
  R: CommandRunner,
  E: SysEnv,
{
  let (reader_half, mut writer) = tokio::io::split(stream);
  let mut reader = BufReader::new(reader_half);

  let request = match read_request(&mut reader, REQUEST_READ_TIMEOUT).await {
    Ok(request) => request,
    Err(err) => {
      let msg = ServerMessage::result(ResultStatus::Denied, err.to_string(), None);
      write_message(&mut writer, &msg).await?;
      return Ok(());
    }
  };

  let mode = lock_mode_for(&request.op);
  let _guard = match ControlLock::try_acquire(&engine.config().lock_path, mode) {
    Ok(LockOutcome::Acquired(guard)) => guard,
    Ok(LockOutcome::Busy) => {
      let msg = ServerMessage::result(
        ResultStatus::Busy,
        "Another control operation is running.",
        None,
      );
      write_message(&mut writer, &msg).await?;
      return Ok(());
    }
    Err(err) => {
      let msg = ServerMessage::result(ResultStatus::Error, err.to_string(), None);
      write_message(&mut writer, &msg).await?;
      return Ok(());
    }
  };

  let terminal = engine.execute(&request.op, peer, &mut writer).await;
  write_message(&mut writer, &terminal).await?;
  Ok(())
}

/// Serves one accepted Unix domain socket connection, extracting `SO_PEERCRED` metadata.
///
/// # Errors
///
/// Returns an error if writing the response to `stream` fails.
pub async fn handle_unix_stream<R, E>(
  stream: UnixStream,
  engine: &ControlEngine<R, E>,
) -> Result<()>
where
  R: CommandRunner,
  E: SysEnv,
{
  let peer = stream
    .peer_cred()
    .ok()
    .map_or_else(PeerInfo::default, |cred| PeerInfo {
      uid: Some(cred.uid()),
      pid: cred.pid(),
    });
  handle_stream(stream, peer, engine).await
}

#[cfg(test)]
#[path = "server_tests.rs"]
mod tests;
