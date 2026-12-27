//! Exercises the robotics sidecar client against loopback servers.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  clippy::unwrap_used,
  reason = "Fixture errors and assertion panics describe test failures"
)]

use std::{error::Error as _, time::Duration};

use anyhow::Context as _;
use axum::{Json, Router, http::StatusCode, routing::post};
use botge_test_support::TestLogs;
use serde_json::json;
use tokio::{
  io::{AsyncReadExt as _, AsyncWriteExt as _},
  net::TcpListener,
};

use super::{ClientError, MAX_BODY_BYTES, MAX_IN_FLIGHT, RoboticsClient};
use crate::{ComposeRolloutRequest, RoboticsError, Secret};

async fn spawn_mock(app: Router) -> anyhow::Result<reqwest::Url> {
  let listener = TcpListener::bind("127.0.0.1:0").await?;
  let addr = listener.local_addr()?;
  tokio::spawn(async move {
    let _server = axum::serve(listener, app).await;
  });
  Ok(reqwest::Url::parse(&format!("http://{addr}"))?)
}

async fn raw_response(payload: &'static [u8]) -> anyhow::Result<reqwest::Url> {
  let listener = TcpListener::bind("127.0.0.1:0").await?;
  let origin = reqwest::Url::parse(&format!("http://{}", listener.local_addr()?))?;
  tokio::spawn(async move {
    if let Ok((mut socket, _)) = listener.accept().await {
      let mut buf = [0u8; 512];
      drop(socket.read(&mut buf).await);
      if !payload.is_empty() {
        drop(socket.write_all(payload).await);
      }
      drop(socket.shutdown().await);
    }
  });
  Ok(origin)
}

fn sample_req() -> ComposeRolloutRequest {
  ComposeRolloutRequest {
    items: Vec::new(),
    animate: true,
    include_diagram: false,
    size: 2,
    pick_order: None,
    column_nudges_m: None,
    park_kick_rad_s: None,
    quantum_telemetry: None,
  }
}

fn ok_body() -> serde_json::Value {
  json!({
    "num_columns": 1,
    "slots": [],
    "min_rim_clearance_m": 0.17,
    "min_jacobian_det": 0.02,
    "lyapunov_initial": 1.0,
    "lyapunov_final": 0.1,
    "sim_steps": 1,
    "frame_count": 1,
    "pick_order": [],
    "media_mime": "image/webp",
    "media_b64": "UklGRg==",
    "diagram_png_b64": null
  })
}

#[tokio::test]
async fn handles_ok_refused_unavailable_invalid_and_url() -> anyhow::Result<()> {
  let logs = TestLogs::default();
  let _logging = tracing::subscriber::set_default(logs.subscriber());
  let url = spawn_mock(Router::new().route(
    "/prefix/v1/compose-rollout",
    post(|headers: axum::http::HeaderMap| async move {
      let auth = headers
        .get("authorization")
        .and_then(|value| value.to_str().ok());
      if auth != Some("Bearer good") {
        return (StatusCode::UNAUTHORIZED, Json(json!({"detail": "bad"})));
      }
      (StatusCode::OK, Json(ok_body()))
    }),
  ))
  .await?;
  let prefixed = reqwest::Url::parse(&format!("{url}prefix"))?;
  let ok_client = RoboticsClient::new(&prefixed, Secret::new("good"))?;
  let response = ok_client.compose_rollout(&sample_req()).await?;
  assert_eq!(response.num_columns, 1);

  let bad_auth = RoboticsClient::new(&prefixed, Secret::new("wrong"))?;
  assert_eq!(
    bad_auth.compose_rollout(&sample_req()).await.unwrap_err(),
    RoboticsError::Refused
  );

  let bad_json_url = spawn_mock(Router::new().route(
    "/v1/compose-rollout",
    post(|| async { (StatusCode::OK, Json(json!({"unexpected": true}))) }),
  ))
  .await?;
  let bad_json = RoboticsClient::new(&bad_json_url, None)?;
  assert_eq!(
    bad_json.compose_rollout(&sample_req()).await.unwrap_err(),
    RoboticsError::Invalid
  );

  let err500_url = spawn_mock(Router::new().route(
    "/v1/compose-rollout",
    post(|| async { (StatusCode::INTERNAL_SERVER_ERROR, "oops") }),
  ))
  .await?;
  let err500 = RoboticsClient::new(&err500_url, None)?;
  assert_eq!(
    err500.compose_rollout(&sample_req()).await.unwrap_err(),
    RoboticsError::Unavailable
  );

  let truncated_url = raw_response(b"HTTP/1.1 200 OK\r\ncontent-length: 64\r\n\r\n{\"num").await?;
  let truncated = RoboticsClient::new(&truncated_url, None)?;
  assert_eq!(
    truncated.compose_rollout(&sample_req()).await.unwrap_err(),
    RoboticsError::Unavailable
  );

  let log_text = logs.text()?;
  assert!(
    log_text.contains("robotics sidecar request failed") && !log_text.contains("wrong"),
    "{log_text}"
  );
  Ok(())
}

#[tokio::test]
async fn enforces_url_timeout_body_limit_and_concurrency_cap() -> anyhow::Result<()> {
  let logs = TestLogs::default();
  let _logging = tracing::subscriber::set_default(logs.subscriber());
  for bad in [
    "ftp://host",
    "data:text/plain,x",
    "http://host?x=1",
    "http://host#frag",
  ] {
    let err = RoboticsClient::new(&reqwest::Url::parse(bad)?, None)
      .err()
      .context("expected Url error")?;
    assert_eq!(
      err.to_string(),
      "the robotics sidecar URL must be an http or https URL with a host and no query or fragment"
    );
    assert!(err.source().is_none());
  }

  let http_err = reqwest::Client::new()
    .get("http://[::1]:0/")
    .send()
    .await
    .err()
    .ok_or_else(|| anyhow::anyhow!("port zero accepted a connection"))?;
  let client_err = ClientError::Http(http_err);
  assert_eq!(
    client_err.to_string(),
    "the robotics sidecar HTTP client could not be built"
  );
  assert!(client_err.source().is_some());

  let slow_url = spawn_mock(Router::new().route(
    "/v1/compose-rollout",
    post(|| async {
      tokio::time::sleep(Duration::from_millis(200)).await;
      (StatusCode::OK, Json(json!({})))
    }),
  ))
  .await?;
  let fast_timeout = RoboticsClient::with_timeout(&slow_url, None, Duration::from_millis(30))?;
  assert_eq!(
    fast_timeout
      .compose_rollout(&sample_req())
      .await
      .unwrap_err(),
    RoboticsError::Unavailable
  );

  let big_url = spawn_mock(Router::new().route(
    "/v1/compose-rollout",
    post(|| async {
      let oversized = vec![b' '; MAX_BODY_BYTES + 16];
      (StatusCode::OK, oversized)
    }),
  ))
  .await?;
  let big_client = RoboticsClient::new(&big_url, None)?;
  assert_eq!(
    big_client.compose_rollout(&sample_req()).await.unwrap_err(),
    RoboticsError::Invalid
  );
  let log_text = logs.text()?;
  assert!(
    log_text.contains("robotics sidecar request failed") && log_text.contains("request timed out"),
    "{log_text}"
  );
  Ok(())
}

#[tokio::test]
async fn enforces_in_flight_concurrency_cap() -> anyhow::Result<()> {
  let busy_url = spawn_mock(Router::new().route(
    "/v1/compose-rollout",
    post(|| async { (StatusCode::INTERNAL_SERVER_ERROR, "done") }),
  ))
  .await?;
  let busy_client = RoboticsClient::new(&busy_url, None)?;
  let held = busy_client
    .in_flight
    .acquire_many(u32::try_from(MAX_IN_FLIGHT)?)
    .await?;
  assert_eq!(
    busy_client
      .compose_rollout(&sample_req())
      .await
      .unwrap_err(),
    RoboticsError::Busy
  );
  drop(held);
  assert_eq!(
    busy_client
      .compose_rollout(&sample_req())
      .await
      .unwrap_err(),
    RoboticsError::Unavailable
  );
  Ok(())
}
