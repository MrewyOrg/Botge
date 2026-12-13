//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use std::{assert_matches, time::Duration};

use anyhow::Result;
use tempfile::tempdir;
use tokio::{
  io::{AsyncBufReadExt as _, AsyncWriteExt as _, BufReader, duplex},
  net::UnixStream,
};

use super::{send_request, send_request_stream};
use crate::{
  DeployService, ImageDigest, InstanceName,
  compose::{
    ControlEngine,
    tests::{MockEnv, MockRunner, assert_err_contains},
  },
  config::InstanceConfig,
  protocol::{Operation, PROTOCOL_VERSION, Request, ResultStatus, ServerMessage},
  server::handle_unix_stream,
};

#[tokio::test]
async fn client_and_server_roundtrip_over_unix_socket_pair() -> Result<()> {
  let dir = tempdir()?;
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.app_dir = dir.path().to_path_buf();
  cfg.home_dir = dir.path().to_path_buf();
  cfg.lock_path = dir.path().join("botge.lock");

  let runner = MockRunner::default();
  let digest = ImageDigest::parse(&format!("sha256:{}", "c".repeat(64)))?;
  let expected_ref = format!("mrewy/botge@{digest}");
  runner.push_ok(format!(
    r#"{{"services":{{"botge":{{"image":"{expected_ref}"}}}}}}"#
  ));
  runner.push_ok("Pulling botge\nContainer healthy\n");
  runner.push_ok("cid-123\n");
  runner.push_ok(format!("{expected_ref}\nhealthy\n"));

  let engine = ControlEngine::new(cfg, runner.clone(), MockEnv { now: 42 });
  let (client_stream, server_stream) = UnixStream::pair()?;

  let server_task = tokio::spawn(async move { handle_unix_stream(server_stream, &engine).await });

  let mut events = Vec::new();
  let result = send_request_stream(
    client_stream,
    &Request {
      v: PROTOCOL_VERSION,
      op: Operation::Deploy {
        service: DeployService::Botge,
        digest: Some(digest),
      },
    },
    Duration::from_secs(5),
    |msg| events.push(msg.clone()),
  )
  .await?;

  tokio::time::timeout(Duration::from_secs(5), server_task).await???;
  assert_matches!(
    result,
    ServerMessage::Result {
      status: ResultStatus::Ok,
      ..
    }
  );
  assert!(
    events
      .iter()
      .any(|msg| matches!(msg, ServerMessage::Event { .. }))
  );
  assert!(
    events
      .iter()
      .any(|msg| matches!(msg, ServerMessage::Log { .. }))
  );
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn client_reports_connect_error_eof_and_malformed_ndjson() -> Result<()> {
  let dir = tempdir()?;
  let missing = dir.path().join("missing.sock");
  let req = Request {
    v: PROTOCOL_VERSION,
    op: Operation::Status,
  };
  assert_err_contains(
    send_request(&missing, &req, Duration::from_secs(1), |_| {}).await,
    "connect",
  );

  // Premature EOF after blank line.
  let (client, server) = duplex(256);
  let server_eof = tokio::spawn(async move {
    let (reader_half, mut writer) = tokio::io::split(server);
    let mut reader = BufReader::new(reader_half);
    let mut line = String::new();
    let _bytes = reader.read_line(&mut line).await?;
    writer.write_all(b"\n").await?;
    writer.shutdown().await?;
    Ok::<(), std::io::Error>(())
  });

  let err = send_request_stream(client, &req, Duration::from_secs(1), |_| {})
    .await
    .err()
    .map_or_else(String::new, |err| err.to_string());
  assert!(err.contains("closed"), "unexpected EOF error: {err}");
  tokio::time::timeout(Duration::from_secs(5), server_eof).await???;

  // Malformed NDJSON line.
  let (client2, server2) = duplex(256);
  let server_bad = tokio::spawn(async move {
    let (reader_half, mut writer) = tokio::io::split(server2);
    let mut reader = BufReader::new(reader_half);
    let mut line = String::new();
    let _bytes = reader.read_line(&mut line).await?;
    writer.write_all(b"{not-ndjson}\n").await?;
    writer.shutdown().await?;
    Ok::<(), std::io::Error>(())
  });

  let bad_err = send_request_stream(client2, &req, Duration::from_secs(1), |_| {})
    .await
    .err()
    .map_or_else(String::new, |err| err.to_string());
  assert!(
    bad_err.contains("Invalid NDJSON"),
    "unexpected parse error: {bad_err}"
  );
  tokio::time::timeout(Duration::from_secs(5), server_bad).await???;

  // Timeout waiting for response.
  let (client3, _server3) = duplex(256);
  assert_err_contains(
    send_request_stream(client3, &req, Duration::from_millis(20), |_| {}).await,
    "Timed out",
  );
  Ok(())
}

/// Mock stream returning I/O errors for client error-path tests.
struct FailingStream {
  /// Whether `poll_write` should fail.
  fail_write: bool,
  /// Whether `poll_flush` should fail.
  fail_flush: bool,
}

impl tokio::io::AsyncRead for FailingStream {
  fn poll_read(
    self: std::pin::Pin<&mut Self>,
    _cx: &mut std::task::Context<'_>,
    _buf: &mut tokio::io::ReadBuf<'_>,
  ) -> std::task::Poll<std::io::Result<()>> {
    std::task::Poll::Ready(Err(std::io::Error::other("read failed")))
  }
}

impl tokio::io::AsyncWrite for FailingStream {
  fn poll_write(
    self: std::pin::Pin<&mut Self>,
    _cx: &mut std::task::Context<'_>,
    buf: &[u8],
  ) -> std::task::Poll<std::io::Result<usize>> {
    if self.fail_write {
      std::task::Poll::Ready(Err(std::io::Error::other("write failed")))
    } else {
      std::task::Poll::Ready(Ok(buf.len()))
    }
  }
  fn poll_flush(
    self: std::pin::Pin<&mut Self>,
    _cx: &mut std::task::Context<'_>,
  ) -> std::task::Poll<std::io::Result<()>> {
    if self.fail_flush {
      std::task::Poll::Ready(Err(std::io::Error::other("flush failed")))
    } else {
      std::task::Poll::Ready(Ok(()))
    }
  }
  fn poll_shutdown(
    self: std::pin::Pin<&mut Self>,
    _cx: &mut std::task::Context<'_>,
  ) -> std::task::Poll<std::io::Result<()>> {
    std::task::Poll::Ready(Ok(()))
  }
}

/// Mock stream that stays pending on write to trigger send timeout.
struct SlowWriteStream;

impl tokio::io::AsyncRead for SlowWriteStream {
  fn poll_read(
    self: std::pin::Pin<&mut Self>,
    _cx: &mut std::task::Context<'_>,
    _buf: &mut tokio::io::ReadBuf<'_>,
  ) -> std::task::Poll<std::io::Result<()>> {
    std::task::Poll::Pending
  }
}

impl tokio::io::AsyncWrite for SlowWriteStream {
  fn poll_write(
    self: std::pin::Pin<&mut Self>,
    _cx: &mut std::task::Context<'_>,
    _buf: &[u8],
  ) -> std::task::Poll<std::io::Result<usize>> {
    std::task::Poll::Pending
  }
  fn poll_flush(
    self: std::pin::Pin<&mut Self>,
    _cx: &mut std::task::Context<'_>,
  ) -> std::task::Poll<std::io::Result<()>> {
    std::task::Poll::Pending
  }
  fn poll_shutdown(
    self: std::pin::Pin<&mut Self>,
    _cx: &mut std::task::Context<'_>,
  ) -> std::task::Poll<std::io::Result<()>> {
    std::task::Poll::Ready(Ok(()))
  }
}

#[tokio::test]
async fn client_reports_stream_io_and_send_timeout_errors() -> Result<()> {
  let req = Request {
    v: PROTOCOL_VERSION,
    op: Operation::Status,
  };
  assert_err_contains(
    send_request_stream(
      FailingStream {
        fail_write: true,
        fail_flush: false,
      },
      &req,
      Duration::from_secs(1),
      |_| {},
    )
    .await,
    "write failed",
  );
  assert_err_contains(
    send_request_stream(
      FailingStream {
        fail_write: false,
        fail_flush: true,
      },
      &req,
      Duration::from_secs(1),
      |_| {},
    )
    .await,
    "flush failed",
  );
  assert_err_contains(
    send_request_stream(
      FailingStream {
        fail_write: false,
        fail_flush: false,
      },
      &req,
      Duration::from_secs(1),
      |_| {},
    )
    .await,
    "read failed",
  );
  assert_err_contains(
    send_request_stream(SlowWriteStream, &req, Duration::from_millis(15), |_| {}).await,
    "Timed out",
  );
  Ok(())
}
