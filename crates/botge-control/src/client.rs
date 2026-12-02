//! Unix domain socket NDJSON client for `botge-control`.

use std::{path::Path, time::Duration};

use anyhow::{Context as _, Result, ensure};
use tokio::{
  io::{AsyncBufReadExt as _, AsyncRead, AsyncWrite, AsyncWriteExt as _, BufReader},
  net::UnixStream,
};

use crate::protocol::{Request, ServerMessage};

/// Connects to `socket_path`, sends `request`, streams events to `on_message`, and returns the final [`ServerMessage::Result`].
///
/// # Errors
///
/// Returns an error on connection failure, timeout, malformed server NDJSON, or premature EOF.
#[cfg_attr(coverage_nightly, coverage(off))]
pub async fn send_request<F>(
  socket_path: &Path,
  request: &Request,
  timeout: Duration,
  on_message: F,
) -> Result<ServerMessage>
where
  F: FnMut(&ServerMessage) + Send,
{
  let stream = tokio::time::timeout(timeout, UnixStream::connect(socket_path))
    .await
    .context("Timed out connecting to control socket.")?
    .context("Unable to connect to control socket.")?;
  send_request_stream(stream, request, timeout, on_message).await
}

/// Sends `request` over an already-connected `stream`, streaming NDJSON events to `on_message`.
///
/// # Errors
///
/// Returns an error on timeout, write failure, malformed server NDJSON, or premature EOF.
pub async fn send_request_stream<S, F>(
  stream: S,
  request: &Request,
  timeout: Duration,
  mut on_message: F,
) -> Result<ServerMessage>
where
  S: AsyncRead + AsyncWrite + Unpin + Send,
  F: FnMut(&ServerMessage) + Send,
{
  let (mut reader_half, mut writer) = tokio::io::split(stream);
  send_request_dyn(
    &mut reader_half,
    &mut writer,
    request,
    timeout,
    &mut on_message,
  )
  .await
}

/// Non-generic implementation of [`send_request_stream`] to avoid duplicate coverage instantiations.
///
/// # Errors
///
/// Returns an error on timeout, write failure, malformed server NDJSON, or premature EOF.
async fn send_request_dyn(
  reader_half: &mut (dyn AsyncRead + Unpin + Send),
  writer: &mut (dyn AsyncWrite + Unpin + Send),
  request: &Request,
  timeout: Duration,
  on_message: &mut (dyn FnMut(&ServerMessage) + Send),
) -> Result<ServerMessage> {
  let mut payload = serde_json::to_string(request).context("Failed to serialize request.")?;
  payload.push('\n');

  tokio::time::timeout(timeout, async {
    writer.write_all(payload.as_bytes()).await?;
    writer.flush().await?;
    Ok::<(), std::io::Error>(())
  })
  .await
  .context("Timed out sending request to control socket.")??;

  let mut reader = BufReader::new(reader_half);
  let mut line = String::new();
  loop {
    line.clear();
    let bytes = tokio::time::timeout(timeout, reader.read_line(&mut line))
      .await
      .context("Timed out waiting for control socket response.")?
      .context("Failed reading from control socket.")?;
    ensure!(bytes > 0, "Control socket closed before sending a result.");

    let trimmed = line.trim();
    if trimmed.is_empty() {
      continue;
    }
    let msg: ServerMessage = serde_json::from_str(trimmed)
      .with_context(|| format!("Invalid NDJSON line from control socket: {trimmed}"))?;
    on_message(&msg);
    if matches!(msg, ServerMessage::Result { .. }) {
      return Ok(msg);
    }
  }
}

#[cfg(test)]
#[path = "client_tests.rs"]
mod tests;
