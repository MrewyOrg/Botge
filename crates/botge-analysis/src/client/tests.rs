//! Exercises the analysis sidecar client against loopback servers for status, body, and URL cases.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Fixture errors and assertion panics describe test failures"
)]

use anyhow::Context as _;
use axum::{Json, Router, http::StatusCode, routing::post};
use botge_test_support::TestLogs;
use serde_json::json;
use tokio::{
  io::{AsyncReadExt as _, AsyncWriteExt as _},
  net::TcpListener,
};

use super::*;

async fn spawn_mock(app: Router) -> anyhow::Result<Url> {
  let listener = TcpListener::bind("127.0.0.1:0").await?;
  let addr = listener.local_addr()?;
  tokio::spawn(async move {
    let _server = axum::serve(listener, app).await;
  });
  Ok(Url::parse(&format!("http://{addr}"))?)
}

async fn raw_response(payload: &'static [u8]) -> anyhow::Result<Url> {
  let listener = TcpListener::bind("127.0.0.1:0").await?;
  let origin = Url::parse(&format!("http://{}", listener.local_addr()?))?;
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

fn sample_req() -> PathIntegralRequest {
  PathIntegralRequest {
    pool_size: 4,
    start_index: 0,
    end_index: 3,
    slices: 2,
    horizon: 2,
    omega: 1.0,
    include_diagram: false,
  }
}

#[tokio::test]
async fn handles_ok_refused_unavailable_invalid_and_url() -> anyhow::Result<()> {
  let logs = TestLogs::default();
  let _logging = tracing::subscriber::set_default(logs.subscriber());

  let url = spawn_mock(Router::new().route(
    "/prefix/v1/path-integral",
    post(|headers: axum::http::HeaderMap| async move {
      let auth = headers.get("authorization").and_then(|v| v.to_str().ok());
      if auth != Some("Bearer good") {
        return (StatusCode::UNAUTHORIZED, Json(json!({"detail": "bad"})));
      }
      (
        StatusCode::OK,
        Json(json!({
          "trajectory": [0, 1, 2, 3],
          "start_coord": -2.0,
          "end_coord": 2.0,
          "interior_coords": [-0.5, 0.5],
          "classical_coords": [-0.4, 0.4],
          "step_size": 0.666_666_7,
          "dispersion_kappa": 1.0,
          "prefactor_ratio": 1.02,
          "classical_action": 1.0,
          "sample_action": 1.1,
          "discrete_observable": 0.3,
          "continuum_observable": 0.29,
          "diagram_png_b64": null
        })),
      )
    }),
  ))
  .await?;

  let prefixed_no_slash = Url::parse(&format!("{url}prefix"))?;
  let ok_client = AnalysisClient::new(&prefixed_no_slash, Secret::new("good"))?;
  let resp = ok_client.evaluate(&sample_req()).await?;
  assert_eq!(resp.trajectory, vec![0, 1, 2, 3]);

  let bad_auth = AnalysisClient::new(&prefixed_no_slash, Secret::new("wrong"))?;
  assert_eq!(
    bad_auth
      .evaluate(&sample_req())
      .await
      .err()
      .context("expected Refused")?,
    AnalysisError::Refused
  );

  let bad_json_url = spawn_mock(Router::new().route(
    "/v1/path-integral",
    post(|| async { (StatusCode::OK, Json(json!({"unexpected": true}))) }),
  ))
  .await?;
  let bad_json = AnalysisClient::new(&bad_json_url, None)?;
  assert_eq!(
    bad_json
      .evaluate(&sample_req())
      .await
      .err()
      .context("expected Invalid")?,
    AnalysisError::Invalid
  );

  let err500_url = spawn_mock(Router::new().route(
    "/v1/path-integral",
    post(|| async { (StatusCode::INTERNAL_SERVER_ERROR, "oops") }),
  ))
  .await?;
  let err500 = AnalysisClient::new(&err500_url, None)?;
  assert_eq!(
    err500
      .evaluate(&sample_req())
      .await
      .err()
      .context("expected Unavailable")?,
    AnalysisError::Unavailable
  );

  let truncated_url = raw_response(b"HTTP/1.1 200 OK\r\ncontent-length: 64\r\n\r\n{\"traj").await?;
  let truncated = AnalysisClient::new(&truncated_url, None)?;
  assert_eq!(
    truncated
      .evaluate(&sample_req())
      .await
      .err()
      .context("expected truncated Unavailable")?,
    AnalysisError::Unavailable
  );

  let log_text = logs.text()?;
  assert!(
    log_text.contains("analysis sidecar request failed") && !log_text.contains("wrong"),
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
    let err = AnalysisClient::new(&Url::parse(bad)?, None)
      .err()
      .context("expected Url error")?;
    assert_eq!(
      err.to_string(),
      "the analysis sidecar URL must be an http or https URL with a host and no query or fragment"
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
    "the analysis sidecar HTTP client could not be built"
  );
  assert!(client_err.source().is_some());

  // Timeout -> Unavailable
  let slow_url = spawn_mock(Router::new().route(
    "/v1/path-integral",
    post(|| async {
      tokio::time::sleep(Duration::from_millis(200)).await;
      (StatusCode::OK, Json(json!({})))
    }),
  ))
  .await?;
  let fast_timeout = AnalysisClient::with_timeout(&slow_url, None, Duration::from_millis(30))?;
  assert_eq!(
    fast_timeout
      .evaluate(&sample_req())
      .await
      .err()
      .context("expected timeout Unavailable")?,
    AnalysisError::Unavailable
  );

  // Oversized body -> Invalid
  let big_url = spawn_mock(Router::new().route(
    "/v1/path-integral",
    post(|| async {
      let oversized = vec![b' '; MAX_BODY_BYTES + 16];
      (StatusCode::OK, oversized)
    }),
  ))
  .await?;
  let big_client = AnalysisClient::new(&big_url, None)?;
  assert_eq!(
    big_client
      .evaluate(&sample_req())
      .await
      .err()
      .context("expected oversized Invalid")?,
    AnalysisError::Invalid
  );
  let log_text = logs.text()?;
  assert!(
    log_text.contains("analysis sidecar request failed") && !log_text.contains("wrong"),
    "{log_text}"
  );
  Ok(())
}

#[tokio::test]
async fn enforces_in_flight_concurrency_cap() -> anyhow::Result<()> {
  // Concurrency cap -> Busy on 5th simultaneous request
  let barrier = std::sync::Arc::new(tokio::sync::Notify::new());
  let server_barrier = std::sync::Arc::clone(&barrier);
  let busy_url = spawn_mock(Router::new().route(
    "/v1/path-integral",
    post(move || {
      let gate = std::sync::Arc::clone(&server_barrier);
      async move {
        gate.notified().await;
        (StatusCode::INTERNAL_SERVER_ERROR, "done")
      }
    }),
  ))
  .await?;
  let busy_client = std::sync::Arc::new(AnalysisClient::new(&busy_url, None)?);
  let mut handles = Vec::new();
  for _ in 0..MAX_IN_FLIGHT {
    let cli = std::sync::Arc::clone(&busy_client);
    handles.push(tokio::spawn(
      async move { cli.evaluate(&sample_req()).await },
    ));
  }
  tokio::task::yield_now().await;
  assert_eq!(
    busy_client
      .evaluate(&sample_req())
      .await
      .err()
      .context("expected Busy")?,
    AnalysisError::Busy
  );
  barrier.notify_waiters();
  for handle in handles {
    drop(handle.await?);
  }
  Ok(())
}
