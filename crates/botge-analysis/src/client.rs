//! Bounded HTTP client for the analysis sidecar's `POST /v1/path-integral`.

use core::{error::Error, fmt};
use std::time::Duration;

use reqwest::{Response, Url, redirect::Policy};
use tokio::sync::Semaphore;

use crate::{AnalysisError, PathIntegralRequest, PathIntegralResponse, Secret};

/// Whole-request deadline for one path-integral evaluation.
const TIMEOUT: Duration = Duration::from_secs(3);

/// Maximum concurrent requests allowed against the analysis sidecar.
const MAX_IN_FLIGHT: usize = 4;

/// Maximum JSON body size accepted (covers <= 128 KiB PNG base64 plus metadata).
const MAX_BODY_BYTES: usize = 256 * 1024;

/// Evaluates bounded Euclidean path integrals on the `FastAPI` sidecar without fallback.
#[derive(Debug)]
pub struct AnalysisClient {
  http: reqwest::Client,
  endpoint: Url,
  secret: Option<Secret>,
  in_flight: Semaphore,
}

impl AnalysisClient {
  /// Targets `v1/path-integral` under `base`'s path with a 3-second deadline and no redirects.
  ///
  /// # Errors
  ///
  /// Returns [`ClientError::Url`] unless `base` is an `http` or `https` URL with a host and no
  /// query or fragment, and [`ClientError::Http`] if the HTTP client cannot be built.
  pub fn new(base: &Url, secret: Option<Secret>) -> Result<Self, ClientError> {
    Self::with_timeout(base, secret, TIMEOUT)
  }

  /// Builds the client with a custom deadline so tests can verify timeouts quickly.
  ///
  /// # Errors
  ///
  /// Returns the same errors as [`Self::new`].
  pub(crate) fn with_timeout(
    base: &Url,
    secret: Option<Secret>,
    timeout: Duration,
  ) -> Result<Self, ClientError> {
    let mut directory = base.clone();
    if !directory.path().ends_with('/') {
      directory.set_path(&format!("{}/", directory.path()));
    }
    let endpoint = directory
      .join("v1/path-integral")
      .ok()
      .filter(|_| {
        matches!(base.scheme(), "http" | "https")
          && base.has_host()
          && base.query().is_none()
          && base.fragment().is_none()
      })
      .ok_or(ClientError::Url)?;
    let http = reqwest::Client::builder()
      .timeout(timeout)
      .redirect(Policy::none())
      .user_agent("Botge")
      .build()
      .map_err(ClientError::Http)?;
    Ok(Self {
      http,
      endpoint,
      secret,
      in_flight: Semaphore::new(MAX_IN_FLIGHT),
    })
  }

  /// Evaluates `request` on the analysis sidecar and returns the strictly decoded response.
  ///
  /// # Errors
  ///
  /// Returns [`AnalysisError::Busy`] when concurrency is saturated, [`AnalysisError::Refused`] for
  /// 4xx responses, [`AnalysisError::Unavailable`] for transport/timeout/5xx errors, and
  /// [`AnalysisError::Invalid`] for oversized or malformed JSON bodies.
  pub async fn evaluate(
    &self,
    request: &PathIntegralRequest,
  ) -> Result<PathIntegralResponse, AnalysisError> {
    let Ok(_permit) = self.in_flight.try_acquire() else {
      return Err(AnalysisError::Busy);
    };
    self.send(request).await.map_err(|Failure(error, detail)| {
      tracing::warn!(
        outcome = error.label(),
        %detail,
        message = "analysis sidecar request failed"
      );
      error
    })
  }

  /// Sends one evaluation request and decodes the JSON response.
  ///
  /// # Errors
  ///
  /// Returns client-safe [`AnalysisError`] variants wrapped with operator log details.
  async fn send(&self, request: &PathIntegralRequest) -> Result<PathIntegralResponse, Failure> {
    let mut builder = self.http.post(self.endpoint.clone()).json(request);
    if let Some(secret) = &self.secret {
      builder = builder.bearer_auth(secret.expose());
    }
    let unavailable =
      |error: reqwest::Error| Failure(AnalysisError::Unavailable, error.without_url().to_string());
    let mut response = builder.send().await.map_err(unavailable)?;
    let status = response.status();
    if !status.is_success() {
      let error = if status.is_client_error() {
        AnalysisError::Refused
      } else {
        AnalysisError::Unavailable
      };
      return Err(Failure(error, format!("HTTP {}", status.as_u16())));
    }
    let body = read_body(&mut response).await?;
    serde_json::from_slice(&body)
      .map_err(|error| Failure(AnalysisError::Invalid, error.to_string()))
  }
}

/// Reads a response body up to [`MAX_BODY_BYTES`].
///
/// # Errors
///
/// Returns [`AnalysisError::Invalid`] if the body exceeds [`MAX_BODY_BYTES`], or
/// [`AnalysisError::Unavailable`] if reading fails.
async fn read_body(response: &mut Response) -> Result<Vec<u8>, Failure> {
  let mut body = Vec::new();
  while let Some(chunk) = response
    .chunk()
    .await
    .map_err(|error| Failure(AnalysisError::Unavailable, error.without_url().to_string()))?
  {
    if body.len() + chunk.len() > MAX_BODY_BYTES {
      return Err(Failure(
        AnalysisError::Invalid,
        format!("response body exceeds {MAX_BODY_BYTES} bytes"),
      ));
    }
    body.extend_from_slice(&chunk);
  }
  Ok(body)
}

struct Failure(AnalysisError, String);

/// Why an [`AnalysisClient`] could not be configured.
#[derive(Debug)]
pub enum ClientError {
  /// Sidecar URL is not an `http` or `https` URL with a host and no query or fragment.
  Url,
  /// Underlying HTTP client failed to initialize.
  Http(reqwest::Error),
}

impl fmt::Display for ClientError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::Url => f.write_str(
        "the analysis sidecar URL must be an http or https URL with a host and no query or fragment",
      ),
      Self::Http(_) => f.write_str("the analysis sidecar HTTP client could not be built"),
    }
  }
}

impl Error for ClientError {
  fn source(&self) -> Option<&(dyn Error + 'static)> {
    match self {
      Self::Url => None,
      Self::Http(error) => Some(error),
    }
  }
}

#[cfg(test)]
mod tests {
  #![expect(
    clippy::missing_errors_doc,
    clippy::missing_panics_doc,
    reason = "Fixture errors and assertion panics describe test failures"
  )]

  use anyhow::Context as _;
  use axum::{Json, Router, http::StatusCode, routing::post};
  use serde_json::json;
  use tokio::net::TcpListener;

  use super::*;

  async fn spawn_mock(app: Router) -> anyhow::Result<Url> {
    let listener = TcpListener::bind("127.0.0.1:0").await?;
    let addr = listener.local_addr()?;
    tokio::spawn(async move {
      let _server = axum::serve(listener, app).await;
    });
    Ok(Url::parse(&format!("http://{addr}"))?)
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
    let url = spawn_mock(Router::new().route(
      "/v1/path-integral",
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

    let ok_client = AnalysisClient::new(&url, Secret::new("good"))?;
    let resp = ok_client.evaluate(&sample_req()).await?;
    assert_eq!(resp.trajectory, vec![0, 1, 2, 3]);

    let bad_auth = AnalysisClient::new(&url, Secret::new("wrong"))?;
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

    Ok(())
  }

  #[tokio::test]
  async fn enforces_url_timeout_body_limit_and_concurrency_cap() -> anyhow::Result<()> {
    assert!(matches!(
      AnalysisClient::new(&Url::parse("ftp://host")?, None),
      Err(ClientError::Url)
    ));
    assert!(matches!(
      AnalysisClient::new(&Url::parse("http://host?x=1")?, None),
      Err(ClientError::Url)
    ));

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
}
