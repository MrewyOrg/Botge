//! Versioned NDJSON control socket wire protocol.

use std::time::Duration;

use anyhow::{Context as _, Result, ensure};
use serde::{Deserialize, Serialize};
use tokio::io::{AsyncBufRead, AsyncBufReadExt as _, AsyncWrite, AsyncWriteExt as _};

use crate::{DeployService, ImageDigest, LogService};

/// Current control socket protocol version.
pub const PROTOCOL_VERSION: u8 = 1;

/// Maximum permitted length of a single incoming JSON request line (bytes).
pub const MAX_REQUEST_BYTES: usize = 1024;

/// Maximum number of log lines a caller may request.
pub const MAX_LOG_LINES: u16 = 500;

/// Default number of log lines when omitted by the caller.
pub const DEFAULT_LOG_LINES: u16 = 100;

/// Client request envelope sent as one JSON line over the Unix control socket.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Request {
  /// Protocol version (must equal [`PROTOCOL_VERSION`]).
  pub v: u8,
  /// Requested operation and parameters.
  #[serde(flatten)]
  pub op: Operation,
}

/// Control operation variants accepted over the Unix domain socket.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum Operation {
  /// Start or reconcile all configured Compose services.
  Up,
  /// Stop all configured Compose services.
  Stop,
  /// Deploy a specific service, optionally pinned to `digest` or explicitly `--unpinned`.
  Deploy {
    /// Target service to deploy.
    service: DeployService,
    /// Optional explicit SHA-256 image digest.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    digest: Option<ImageDigest>,
    /// Explicitly allow pulling `:latest` when no digest is pinned.
    #[serde(default)]
    unpinned: bool,
  },
  /// Roll back a service to its previous verified digest or an explicit digest.
  Rollback {
    /// Target service to roll back.
    service: DeployService,
    /// Optional explicit SHA-256 image digest to roll back to.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    digest: Option<ImageDigest>,
  },
  /// Query container health, pinned digests, enabled stacks, and lock state.
  Status,
  /// Stream a bounded tail of container logs.
  Logs {
    /// Service whose logs are requested.
    service: LogService,
    /// Number of trailing lines requested (`1..=500`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    lines: Option<u16>,
  },
  /// Prune unused Botge images not referenced by running containers or rollback history.
  Prune,
}

/// Output stream label for streamed command log lines.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StreamKind {
  /// Standard output.
  Stdout,
  /// Standard error.
  Stderr,
}

/// Terminal outcome status of a control request.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ResultStatus {
  /// Operation completed successfully.
  Ok,
  /// Operation failed; check `message` and prior events.
  Error,
  /// Another incompatible operation holds the advisory lock.
  Busy,
  /// Request was malformed, unsupported, or rejected.
  Denied,
}

/// Server-to-client NDJSON message streamed over the Unix control socket.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case")]
pub enum ServerMessage {
  /// Streamed subprocess output line.
  Log {
    /// Protocol version.
    v: u8,
    /// Source stream (`stdout` or `stderr`).
    stream: StreamKind,
    /// Log line text.
    line: String,
  },
  /// Structured lifecycle stage notification.
  Event {
    /// Protocol version.
    v: u8,
    /// Short stage identifier.
    stage: String,
    /// Human-readable progress message.
    message: String,
  },
  /// Terminal response line ending the stream.
  Result {
    /// Protocol version.
    v: u8,
    /// Outcome status.
    status: ResultStatus,
    /// Human-readable summary message.
    message: String,
    /// Optional structured payload (e.g. `status` output).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    data: Option<serde_json::Value>,
  },
}

impl ServerMessage {
  /// Constructs a terminal [`ServerMessage::Result`] with [`PROTOCOL_VERSION`].
  #[must_use]
  pub fn result(
    status: ResultStatus,
    message: impl Into<String>,
    data: Option<serde_json::Value>,
  ) -> Self {
    Self::Result {
      v: PROTOCOL_VERSION,
      status,
      message: message.into(),
      data,
    }
  }
}

/// Reads and validates one bounded NDJSON [`Request`] from `reader` within `timeout`.
///
/// # Errors
///
/// Returns an error on timeout, EOF, lines exceeding [`MAX_REQUEST_BYTES`], invalid JSON,
/// unsupported protocol version, or out-of-bounds parameters.
pub async fn read_request<R: AsyncBufRead + Unpin + Send>(
  reader: &mut R,
  timeout: Duration,
) -> Result<Request> {
  read_request_dyn(reader, timeout).await
}

/// Non-generic implementation of [`read_request`].
///
/// # Errors
///
/// Returns an error on timeout, EOF, size overflow, invalid UTF-8, or invalid request payload.
async fn read_request_dyn(
  reader: &mut (dyn AsyncBufRead + Unpin + Send),
  timeout: Duration,
) -> Result<Request> {
  let raw = tokio::time::timeout(timeout, async {
    let mut buf = Vec::new();
    loop {
      let chunk = reader.fill_buf().await?;
      if chunk.is_empty() {
        break;
      }
      if let Some(newline_pos) = chunk.iter().position(|byte| *byte == b'\n') {
        let slice = chunk.get(..=newline_pos).unwrap_or(chunk);
        ensure!(
          buf.len().saturating_add(slice.len()) <= MAX_REQUEST_BYTES,
          "Request exceeds maximum size of {MAX_REQUEST_BYTES} bytes."
        );
        buf.extend_from_slice(slice);
        let consumed = slice.len();
        reader.consume(consumed);
        break;
      }
      ensure!(
        buf.len().saturating_add(chunk.len()) <= MAX_REQUEST_BYTES,
        "Request exceeds maximum size of {MAX_REQUEST_BYTES} bytes."
      );
      buf.extend_from_slice(chunk);
      let consumed = chunk.len();
      reader.consume(consumed);
    }
    Ok::<Vec<u8>, anyhow::Error>(buf)
  })
  .await
  .context("Timed out waiting for control request.")??;

  ensure!(!raw.is_empty(), "Empty control request.");
  let line = String::from_utf8(raw).context("Request is not valid UTF-8.")?;
  let trimmed = line.trim();
  ensure!(!trimmed.is_empty(), "Blank control request.");

  let request: Request = serde_json::from_str(trimmed).context("Invalid control request JSON.")?;
  ensure!(
    request.v == PROTOCOL_VERSION,
    "Unsupported protocol version: {}",
    request.v
  );
  if let Operation::Logs {
    lines: Some(count), ..
  } = request.op
  {
    ensure!(
      (1..=MAX_LOG_LINES).contains(&count),
      "Log line count must be between 1 and {MAX_LOG_LINES}."
    );
  }
  Ok(request)
}

/// Serializes and writes one NDJSON [`ServerMessage`] line and flushes `writer`.
///
/// # Errors
///
/// Returns an error if JSON serialization or socket/stream writing fails.
pub async fn write_message<W: AsyncWrite + Unpin + Send>(
  writer: &mut W,
  message: &ServerMessage,
) -> Result<()> {
  write_message_dyn(writer, message).await
}

/// Non-generic implementation of [`write_message`].
///
/// # Errors
///
/// Returns an error if JSON serialization or socket/stream writing fails.
async fn write_message_dyn(
  writer: &mut (dyn AsyncWrite + Unpin + Send),
  message: &ServerMessage,
) -> Result<()> {
  let mut encoded = serde_json::to_string(message).context("Failed to serialize response.")?;
  encoded.push('\n');
  writer.write_all(encoded.as_bytes()).await?;
  writer.flush().await?;
  Ok(())
}

#[cfg(test)]
#[path = "protocol_tests.rs"]
mod tests;
