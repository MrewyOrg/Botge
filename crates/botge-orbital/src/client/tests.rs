//! Exercises the orbital sidecar client against loopback servers.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  clippy::unwrap_used,
  reason = "Fixture errors and assertion panics describe test failures"
)]

use std::{error::Error as _, time::Duration};

use anyhow::Context as _;
use axum::{Json, Router, http::StatusCode, routing::post};
use serde_json::json;
use tokio::{
  io::{AsyncReadExt as _, AsyncWriteExt as _},
  net::TcpListener,
};

use super::{ClientError, MAX_BODY_BYTES, MAX_IN_FLIGHT, OrbitalClient};
use crate::{OrbitalError, OrbitalItemRequest, OrbitalRolloutRequest, Scenario, Secret};

fn sample_request() -> OrbitalRolloutRequest {
  OrbitalRolloutRequest {
    items: vec![
      OrbitalItemRequest {
        name: "A".into(),
        overlay: false,
        sprite_png_b64: None,
      },
      OrbitalItemRequest {
        name: "B".into(),
        overlay: false,
        sprite_png_b64: None,
      },
      OrbitalItemRequest {
        name: "C".into(),
        overlay: false,
        sprite_png_b64: None,
      },
    ],
    scenario: Scenario::Classic,
    animate: true,
    include_diagram: false,
    size: 2,
  }
}

async fn spawn_mock(app: Router) -> anyhow::Result<reqwest::Url> {
  let listener = TcpListener::bind("127.0.0.1:0").await?;
  let addr = listener.local_addr()?;
  tokio::spawn(async move {
    let _server = axum::serve(listener, app).await;
  });
  Ok(reqwest::Url::parse(&format!("http://{addr}"))?)
}

#[test]
fn rejects_invalid_base_urls_and_displays_errors() {
  for raw in [
    "ftp://example.com",
    "http://example.com?q=1",
    "http://example.com#frag",
  ] {
    let url = reqwest::Url::parse(raw).unwrap();
    let err = OrbitalClient::new(&url, None).unwrap_err();
    assert!(matches!(err, ClientError::Url));
    assert!(err.source().is_none());
    assert!(err.to_string().contains("http or https"));
  }
}

#[cfg_attr(miri, ignore)]
#[tokio::test]
async fn rollout_succeeds_and_forwards_bearer_secret() -> anyhow::Result<()> {
  let app = Router::new().route(
    "/v1/rollout",
    post(
      |headers: axum::http::HeaderMap, Json(_req): Json<OrbitalRolloutRequest>| async move {
        if headers.get("authorization").and_then(|v| v.to_str().ok()) != Some("Bearer top-secret") {
          return (StatusCode::UNAUTHORIZED, Json(json!({"detail": "nope"})));
        }
        (
          StatusCode::OK,
          Json(json!({
            "scenario": "classic",
            "initial_energy": -2.0,
            "initial_ang_mom": -0.21,
            "max_energy_drift": 1e-6,
            "max_ang_mom_drift": 1e-12,
            "min_inertia": 0.2,
            "sundman_floor": 1.350_562_5e-9,
            "min_separation": 0.01,
            "final_ftle": 1.1,
            "sim_steps": 15919,
            "frame_count": 80,
            "media_mime": "image/webp",
            "media_b64": "UklGRhAAAABXRUJQ",
            "diagram_png_b64": null
          })),
        )
      },
    ),
  );
  let ok_url = reqwest::Url::parse("http://example.com/sub").unwrap();
  OrbitalClient::new(&ok_url, None).unwrap();
  let tls_url = reqwest::Url::parse("https://example.com/").unwrap();
  OrbitalClient::new(&tls_url, None).unwrap();
  let base = spawn_mock(app).await?;
  let client = OrbitalClient::new(&base, Secret::new("top-secret"))?;
  let resp = client.rollout(&sample_request()).await?;
  assert_eq!(resp.scenario, Scenario::Classic);
  assert_eq!(resp.sim_steps, 15919);

  let unauth = OrbitalClient::new(&base, None)?;
  assert_eq!(
    unauth.rollout(&sample_request()).await.unwrap_err(),
    OrbitalError::Refused
  );
  Ok(())
}

#[cfg_attr(miri, ignore)]
#[tokio::test]
async fn maps_5xx_malformed_oversized_timeout_and_busy() -> anyhow::Result<()> {
  let err_app = Router::new().route(
    "/v1/rollout",
    post(|| async { (StatusCode::BAD_GATEWAY, "down") }),
  );
  let err_url = spawn_mock(err_app).await?;
  let err_client = OrbitalClient::new(&err_url, None)?;
  assert_eq!(
    err_client.rollout(&sample_request()).await.unwrap_err(),
    OrbitalError::Unavailable
  );

  let bad_json_app = Router::new().route("/v1/rollout", post(|| async { "not-json" }));
  let bad_url = spawn_mock(bad_json_app).await?;
  let bad_client = OrbitalClient::new(&bad_url, None)?;
  assert_eq!(
    bad_client.rollout(&sample_request()).await.unwrap_err(),
    OrbitalError::Invalid
  );

  let listener = TcpListener::bind("127.0.0.1:0").await?;
  let big_url = reqwest::Url::parse(&format!("http://{}", listener.local_addr()?))?;
  tokio::spawn(async move {
    if let Ok((mut socket, _)) = listener.accept().await {
      let mut buf = [0u8; 512];
      drop(socket.read(&mut buf).await);
      let head = format!(
        "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        MAX_BODY_BYTES + 1
      );
      drop(socket.write_all(head.as_bytes()).await);
      let chunk = vec![b'a'; 64 * 1024];
      let mut sent = 0;
      while sent < MAX_BODY_BYTES + 1 {
        if socket.write_all(&chunk).await.is_err() {
          break;
        }
        sent += chunk.len();
      }
    }
  });
  let big_client = OrbitalClient::new(&big_url, None)?;
  assert_eq!(
    big_client.rollout(&sample_request()).await.unwrap_err(),
    OrbitalError::Invalid
  );

  let slow_app = Router::new().route(
    "/v1/rollout",
    post(|| async {
      tokio::time::sleep(Duration::from_millis(200)).await;
      "ok"
    }),
  );
  let slow_url = spawn_mock(slow_app).await?;
  let slow_client = OrbitalClient::with_timeout(&slow_url, None, Duration::from_millis(30))?;
  assert_eq!(
    slow_client.rollout(&sample_request()).await.unwrap_err(),
    OrbitalError::Unavailable
  );

  let _permits: Vec<_> = std::iter::repeat_with(|| {
    slow_client
      .in_flight
      .try_acquire()
      .context("permit")
      .unwrap()
  })
  .take(MAX_IN_FLIGHT)
  .collect();
  assert_eq!(
    slow_client.rollout(&sample_request()).await.unwrap_err(),
    OrbitalError::Busy
  );

  let trunc_listener = TcpListener::bind("127.0.0.1:0").await?;
  let trunc_url = reqwest::Url::parse(&format!("http://{}", trunc_listener.local_addr()?))?;
  tokio::spawn(async move {
    if let Ok((mut socket, _)) = trunc_listener.accept().await {
      let mut buf = [0u8; 512];
      drop(socket.read(&mut buf).await);
      let head = "HTTP/1.1 200 OK\r\nContent-Length: 50\r\nConnection: close\r\n\r\nhi";
      drop(socket.write_all(head.as_bytes()).await);
      drop(socket.shutdown().await);
    }
  });
  let trunc_client = OrbitalClient::new(&trunc_url, None)?;
  assert_eq!(
    trunc_client.rollout(&sample_request()).await.unwrap_err(),
    OrbitalError::Unavailable
  );

  let http_err = reqwest::Client::new()
    .get("http://[::1]:0/")
    .send()
    .await
    .err()
    .ok_or_else(|| anyhow::anyhow!("port zero accepted a connection"))?;
  let client_err = ClientError::Http(http_err);
  assert_eq!(
    client_err.to_string(),
    "the orbital sidecar HTTP client could not be built"
  );
  assert!(client_err.source().is_some());
  Ok(())
}
