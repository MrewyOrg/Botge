//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use std::time::Duration;

use anyhow::Result;
use tokio::io::{AsyncWriteExt as _, BufReader, duplex};

use super::{
  MAX_LOG_LINES, MAX_REQUEST_BYTES, Operation, PROTOCOL_VERSION, Request, ResultStatus,
  ServerMessage, StreamKind, read_request, write_message,
};
use crate::{DeployService, ImageDigest, LogService, compose::tests::assert_err_contains};

#[tokio::test]
async fn read_request_parses_all_valid_operations() -> Result<()> {
  let digest = ImageDigest::parse(&format!("sha256:{}", "b".repeat(64)))?;
  let cases = [
    Request {
      v: PROTOCOL_VERSION,
      op: Operation::Up,
    },
    Request {
      v: PROTOCOL_VERSION,
      op: Operation::Stop,
    },
    Request {
      v: PROTOCOL_VERSION,
      op: Operation::Deploy {
        service: DeployService::Botge,
        digest: Some(digest.clone()),
      },
    },
    Request {
      v: PROTOCOL_VERSION,
      op: Operation::Rollback {
        service: DeployService::Quantum,
        digest: Some(digest),
      },
    },
    Request {
      v: PROTOCOL_VERSION,
      op: Operation::Status,
    },
    Request {
      v: PROTOCOL_VERSION,
      op: Operation::Logs {
        service: LogService::Nginx,
        lines: Some(MAX_LOG_LINES),
      },
    },
    Request {
      v: PROTOCOL_VERSION,
      op: Operation::Prune,
    },
  ];

  for expected in cases {
    let encoded = format!("{}\n", serde_json::to_string(&expected)?);
    let mut reader = BufReader::new(encoded.as_bytes());
    let actual = read_request(&mut reader, Duration::from_secs(1)).await?;
    assert_eq!(actual, expected);
  }

  // Multi-chunk read without initial newline exercises the continuation branch.
  let (mut client, server) = duplex(16);
  let writer_task = tokio::spawn(async move {
    client.write_all(br#"{"v":1,"op":"status"}"#).await?;
    tokio::time::sleep(Duration::from_millis(5)).await;
    client.write_all(b"\n").await?;
    Ok::<(), std::io::Error>(())
  });
  let mut chunked_reader = BufReader::with_capacity(8, server);
  let parsed = read_request(&mut chunked_reader, Duration::from_secs(1)).await?;
  assert_eq!(parsed.op, Operation::Status);
  writer_task.await??;

  // Multi-byte UTF-8 character split across 1-byte BufReader chunks decodes cleanly.
  let utf8_payload = "{\"v\":1,\"op\":\"status\",\"note\":\"é\"}\n";
  let mut split_reader = BufReader::with_capacity(1, utf8_payload.as_bytes());
  assert_eq!(
    read_request(&mut split_reader, Duration::from_secs(1))
      .await?
      .op,
    Operation::Status
  );
  Ok(())
}

#[tokio::test]
async fn read_request_rejects_invalid_inputs_and_timeouts() -> Result<()> {
  for (payload, needle) in [
    (String::new(), "Empty control request"),
    ("   \n".to_owned(), "Blank control request"),
    ("{not json}\n".to_owned(), "Invalid control request JSON"),
    (
      "{\"v\":99,\"op\":\"status\"}\n".to_owned(),
      "protocol version",
    ),
    (
      "{\"v\":1,\"op\":\"logs\",\"service\":\"botge\",\"lines\":0}\n".to_owned(),
      "Log line count",
    ),
    (
      "{\"v\":1,\"op\":\"logs\",\"service\":\"botge\",\"lines\":501}\n".to_owned(),
      "Log line count",
    ),
    (
      format!(
        "{{\"v\":1,\"op\":\"status\",\"pad\":\"{}\"}}\n",
        "x".repeat(MAX_REQUEST_BYTES)
      ),
      "exceeds maximum size",
    ),
    (
      format!(
        "{{\"v\":1,\"op\":\"status\",\"pad\":\"{}\"}}",
        "x".repeat(MAX_REQUEST_BYTES)
      ),
      "exceeds maximum size",
    ),
  ] {
    let mut reader = BufReader::new(payload.as_bytes());
    assert_err_contains(
      read_request(&mut reader, Duration::from_secs(1)).await,
      needle,
    );
  }

  let invalid_utf8: &[u8] = &[0xff, 0xfe, b'\n'];
  let mut bad_utf8_reader = BufReader::new(invalid_utf8);
  assert_err_contains(
    read_request(&mut bad_utf8_reader, Duration::from_secs(1)).await,
    "UTF-8",
  );

  let invalid_utf8_eof: &[u8] = &[0xff, 0xfe];
  let mut bad_utf8_eof_reader = BufReader::new(invalid_utf8_eof);
  assert_err_contains(
    read_request(&mut bad_utf8_eof_reader, Duration::from_secs(1)).await,
    "UTF-8",
  );

  let (_client, server) = duplex(64);
  let mut slow_reader = BufReader::new(server);
  assert_err_contains(
    read_request(&mut slow_reader, Duration::from_millis(20)).await,
    "Timed out",
  );
  Ok(())
}

#[tokio::test]
async fn write_message_streams_valid_ndjson_lines() -> Result<()> {
  let mut buffer = Vec::new();
  let messages = [
    ServerMessage::Event {
      v: PROTOCOL_VERSION,
      stage: "pull".to_owned(),
      message: "Pulling image".to_owned(),
    },
    ServerMessage::Log {
      v: PROTOCOL_VERSION,
      stream: StreamKind::Stderr,
      line: "Container healthy".to_owned(),
    },
    ServerMessage::result(
      ResultStatus::Ok,
      "Deployed",
      Some(serde_json::json!({ "service": "botge" })),
    ),
  ];

  for msg in &messages {
    write_message(&mut buffer, msg).await?;
  }

  let text = String::from_utf8(buffer)?;
  let decoded: Vec<ServerMessage> = text
    .lines()
    .map(serde_json::from_str)
    .collect::<std::result::Result<Vec<_>, _>>()?;
  assert_eq!(decoded, messages);

  // Writing to a closed duplex stream returns an error.
  let (mut closed_writer, reader) = duplex(8);
  drop(reader);
  assert_err_contains(
    write_message(
      &mut closed_writer,
      &ServerMessage::result(ResultStatus::Error, "closed", None),
    )
    .await,
    "pipe",
  );

  // Failing AsyncRead / AsyncWrite covers fill_buf, write_all, and flush error paths.
  let mut fail_reader = BufReader::new(FailingIo { fail_write: true });
  assert_err_contains(
    read_request(&mut fail_reader, Duration::from_secs(1)).await,
    "read failed",
  );
  let mut fail_writer = FailingIo { fail_write: true };
  assert_err_contains(
    write_message(
      &mut fail_writer,
      &ServerMessage::result(ResultStatus::Ok, "ok", None),
    )
    .await,
    "write failed",
  );
  let mut fail_flusher = FailingIo { fail_write: false };
  assert_err_contains(
    write_message(
      &mut fail_flusher,
      &ServerMessage::result(ResultStatus::Ok, "ok", None),
    )
    .await,
    "flush failed",
  );
  Ok(())
}

/// Mock stream returning I/O errors for protocol error-path tests.
struct FailingIo {
  /// Whether `poll_write` should return an error.
  fail_write: bool,
}

impl tokio::io::AsyncRead for FailingIo {
  fn poll_read(
    self: std::pin::Pin<&mut Self>,
    _cx: &mut std::task::Context<'_>,
    _buf: &mut tokio::io::ReadBuf<'_>,
  ) -> std::task::Poll<std::io::Result<()>> {
    std::task::Poll::Ready(Err(std::io::Error::other("read failed")))
  }
}

impl tokio::io::AsyncWrite for FailingIo {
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
    std::task::Poll::Ready(Err(std::io::Error::other("flush failed")))
  }
  fn poll_shutdown(
    self: std::pin::Pin<&mut Self>,
    _cx: &mut std::task::Context<'_>,
  ) -> std::task::Poll<std::io::Result<()>> {
    std::task::Poll::Ready(Ok(()))
  }
}
