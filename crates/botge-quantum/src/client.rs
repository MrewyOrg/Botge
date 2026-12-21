//! The bounded HTTP client for the Q# sidecar's `POST /v1/entangle` and `POST /v1/talbot`.

use core::{error::Error, fmt};
use std::time::Duration;

use reqwest::{Response, StatusCode, Url, redirect::Policy};
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use tokio::sync::Semaphore;

use crate::{
  EntangleRequest, GroverMaskRequest, GroverMaskSample, Huckel4Request, Huckel4Sample, QaoaSample,
  QaoaScheduleRequest, QuadEntangleRequest, QuadSample, QuantumError, Sample, Secret,
  TalbotRequest, TalbotResponse,
};

/// Whole-request deadline, including time queued behind the sidecar's sampling lock.
///
/// The sidecar waits at most 10 s for its lock and then samples for at most 15 s, answering
/// HTTP 503 when either runs out. This deadline outlasts both, so the sidecar never samples for
/// a request the bot has given up on, and its 503 arrives before a client timeout.
const TIMEOUT: Duration = Duration::from_secs(30);

/// Requests that may wait on the sidecar at once; it serializes sampling behind one lock.
const MAX_IN_FLIGHT: usize = 4;

/// Largest response body read for `/v1/entangle`; a valid sample is under 100 bytes.
const MAX_BODY_BYTES: usize = 1024;

/// Largest response body read for `/v1/talbot` (base64 animated WebP + optional carpet + counts).
const MAX_TALBOT_BODY_BYTES: usize = 4 * 1024 * 1024;

/// The `detail` of the sidecar's HTTP 503 when rejection sampling runs out of shots.
const EXHAUSTED_DETAIL: &str = "rejection sampling budget exhausted";

/// The `detail` of the sidecar's HTTP 503 when Talbot sampling exceeds its budget.
const TALBOT_EXHAUSTED_DETAIL: &str = "talbot sampling budget exhausted";

/// The `detail` of the sidecar's HTTP 503 when quad rejection sampling exceeds its budget.
const QUAD_EXHAUSTED_DETAIL: &str = "quad rejection sampling budget exhausted";

/// The `detail` of the sidecar's HTTP 503 when QAOA rejection sampling exceeds its budget.
const QAOA_EXHAUSTED_DETAIL: &str = "qaoa rejection sampling budget exhausted";

/// The `detail` of the sidecar's HTTP 503 when Grover sampling exceeds its budget.
const GROVER_EXHAUSTED_DETAIL: &str = "grover rejection sampling budget exhausted";

/// The `detail` of the sidecar's HTTP 503 when Hückel sampling exceeds its budget.
const HUCKEL_EXHAUSTED_DETAIL: &str = "huckel sampling budget exhausted";

/// The `detail` of the sidecar's HTTP 503 when a request waited too long for its sampling lock.
const BUSY_DETAIL: &str = "sidecar busy";

/// Sends entanglement and Talbot requests to the Q# sidecar without retries or classical fallback.
#[derive(Debug)]
pub struct QuantumClient {
  http: reqwest::Client,
  endpoint: Url,
  talbot_endpoint: Url,
  quad_endpoint: Url,
  qaoa_endpoint: Url,
  grover_endpoint: Url,
  huckel_endpoint: Url,
  secret: Option<Secret>,
  in_flight: Semaphore,
}

impl QuantumClient {
  /// Targets `v1/entangle` under `base`'s path with a thirty-second deadline and no redirects.
  ///
  /// `secret`, when present, is sent as a Bearer token.
  ///
  /// # Errors
  ///
  /// Returns [`ClientError::Url`] unless `base` is an `http` or `https` URL with a host and no
  /// query or fragment, and [`ClientError::Http`] if the HTTP client cannot be built.
  pub fn new(base: &Url, secret: Option<Secret>) -> Result<Self, ClientError> {
    Self::with_timeout(base, secret, TIMEOUT)
  }

  /// Builds the client with a custom deadline so tests can exercise timeouts quickly.
  ///
  /// # Errors
  ///
  /// Returns the same errors as [`Self::new`].
  pub(crate) fn with_timeout(
    base: &Url,
    secret: Option<Secret>,
    timeout: Duration,
  ) -> Result<Self, ClientError> {
    // Every parsed `http` or `https` URL has a host, so the scheme check is sufficient. A base
    // path without a trailing slash is treated as a directory rather than replaced, and a query
    // or fragment, which joining would silently drop, is rejected.
    let mut directory = base.clone();
    if !directory.path().ends_with('/') {
      directory.set_path(&format!("{}/", directory.path()));
    }
    let valid_base = matches!(base.scheme(), "http" | "https")
      && base.query().is_none()
      && base.fragment().is_none();
    if !valid_base {
      return Err(ClientError::Url);
    }
    let endpoint = directory
      .join("v1/entangle")
      .map_err(|_err| ClientError::Url)?;
    let talbot_endpoint = directory
      .join("v1/talbot")
      .map_err(|_err| ClientError::Url)?;
    let quad_endpoint = directory
      .join("v1/entangle-quad")
      .map_err(|_err| ClientError::Url)?;
    let qaoa_endpoint = directory
      .join("v1/qaoa-schedule")
      .map_err(|_err| ClientError::Url)?;
    let grover_endpoint = directory
      .join("v1/grover-mask")
      .map_err(|_err| ClientError::Url)?;
    let huckel_endpoint = directory
      .join("v1/huckel4")
      .map_err(|_err| ClientError::Url)?;
    let http = reqwest::Client::builder()
      .timeout(timeout)
      .redirect(Policy::none())
      .user_agent("Botge")
      .build()
      .map_err(ClientError::Http)?;
    Ok(Self {
      http,
      endpoint,
      talbot_endpoint,
      quad_endpoint,
      qaoa_endpoint,
      grover_endpoint,
      huckel_endpoint,
      secret,
      in_flight: Semaphore::new(MAX_IN_FLIGHT),
    })
  }

  /// Requests one accepted shot of the circuit for `request`.
  ///
  /// The sample is decoded strictly but not checked against the pools; pass it to
  /// [`Plan::resolve`](crate::Plan::resolve).
  ///
  /// # Errors
  ///
  /// Returns [`QuantumError::Busy`] when too many requests are waiting, [`QuantumError::Exhausted`]
  /// for the sidecar's rejection-sampling HTTP 503, [`QuantumError::Refused`] for 4xx statuses,
  /// [`QuantumError::Unavailable`] for connection failures, timeouts and other statuses, and
  /// [`QuantumError::Invalid`] for an oversized or malformed body.
  pub async fn entangle(&self, request: &EntangleRequest) -> Result<Sample, QuantumError> {
    self
      .post_json(
        &self.endpoint,
        request,
        MAX_BODY_BYTES,
        "quantum sidecar request failed",
      )
      .await
  }

  /// Requests Q#-sampled 2D Talbot revival counts and rendered media for `request`.
  ///
  /// # Errors
  ///
  /// Returns [`QuantumError::Busy`] when too many requests are waiting or the sidecar is busy,
  /// [`QuantumError::Exhausted`] when the Talbot sampling budget expires,
  /// [`QuantumError::Refused`] for 4xx statuses, [`QuantumError::Unavailable`] for connection
  /// failures, timeouts and other statuses, and [`QuantumError::Invalid`] for malformed or
  /// oversized bodies.
  pub async fn talbot(&self, request: &TalbotRequest) -> Result<TalbotResponse, QuantumError> {
    self
      .post_json(
        &self.talbot_endpoint,
        request,
        MAX_TALBOT_BODY_BYTES,
        "quantum talbot sidecar request failed",
      )
      .await
  }

  /// Requests one accepted 4-party Spectral GHZ shot for `request`.
  ///
  /// # Errors
  ///
  /// Returns [`QuantumError`] when busy, exhausted, refused, unavailable, or invalid.
  pub async fn entangle_quad(
    &self,
    request: &QuadEntangleRequest,
  ) -> Result<QuadSample, QuantumError> {
    self
      .post_json(
        &self.quad_endpoint,
        request,
        MAX_BODY_BYTES,
        "quantum quad sidecar request failed",
      )
      .await
  }

  /// Requests one accepted GM-QAOA-1 schedule index for `request`.
  ///
  /// # Errors
  ///
  /// Returns [`QuantumError`] when busy, exhausted, refused, unavailable, or invalid.
  pub async fn qaoa_schedule(
    &self,
    request: &QaoaScheduleRequest,
  ) -> Result<QaoaSample, QuantumError> {
    self
      .post_json(
        &self.qaoa_endpoint,
        request,
        MAX_BODY_BYTES,
        "quantum qaoa sidecar request failed",
      )
      .await
  }

  /// Requests one accepted 5-qubit Grover mask index for `request`.
  ///
  /// # Errors
  ///
  /// Returns [`QuantumError`] when busy, exhausted, refused, unavailable, or invalid.
  pub async fn grover_mask(
    &self,
    request: &GroverMaskRequest,
  ) -> Result<GroverMaskSample, QuantumError> {
    self
      .post_json(
        &self.grover_endpoint,
        request,
        MAX_BODY_BYTES,
        "quantum grover sidecar request failed",
      )
      .await
  }

  /// Requests one 4-site Trotterized Hückel π-electron measurement summary.
  ///
  /// # Errors
  ///
  /// Returns [`QuantumError`] when busy, exhausted, refused, unavailable, or invalid.
  pub async fn huckel4(&self, request: &Huckel4Request) -> Result<Huckel4Sample, QuantumError> {
    self
      .post_json(
        &self.huckel_endpoint,
        request,
        MAX_BODY_BYTES,
        "quantum huckel sidecar request failed",
      )
      .await
  }

  /// Acquires an in-flight permit, posts JSON to `endpoint`, and logs failures with `message`.
  ///
  /// # Errors
  ///
  /// Returns [`QuantumError`] when busy, exhausted, refused, unavailable, or invalid.
  async fn post_json<Req: Serialize + Sync, Resp: DeserializeOwned>(
    &self,
    endpoint: &Url,
    request: &Req,
    max_body_bytes: usize,
    message: &'static str,
  ) -> Result<Resp, QuantumError> {
    let Ok(_permit) = self.in_flight.try_acquire() else {
      return Err(QuantumError::Busy);
    };
    self
      .send_json(endpoint, request, max_body_bytes)
      .await
      .map_err(|Failure(error, detail)| {
        tracing::warn!(outcome = error.label(), %detail, message);
        error
      })
  }

  /// Sends one JSON POST request and decodes the body, keeping failure details for the log.
  ///
  /// # Errors
  ///
  /// Returns the [`QuantumError`] paired with diagnostic detail for operator logs.
  async fn send_json<Req: Serialize + Sync, Resp: DeserializeOwned>(
    &self,
    endpoint: &Url,
    request: &Req,
    max_body_bytes: usize,
  ) -> Result<Resp, Failure> {
    let mut builder = self.http.post(endpoint.clone()).json(request);
    if let Some(secret) = &self.secret {
      builder = builder.bearer_auth(secret.expose());
    }
    let unavailable =
      |error: reqwest::Error| Failure(QuantumError::Unavailable, error.without_url().to_string());
    let mut response = builder.send().await.map_err(unavailable)?;
    let status = response.status();
    if !status.is_success() {
      // Only the sampler's own 503 means exhaustion or busy; any other 503, such as one from a
      // proxy in front of the sidecar, means the sidecar is unavailable.
      let error = if status == StatusCode::SERVICE_UNAVAILABLE {
        match read_body(&mut response, MAX_BODY_BYTES)
          .await
          .ok()
          .as_deref()
          .and_then(detail)
          .as_deref()
        {
          Some(
            EXHAUSTED_DETAIL
            | TALBOT_EXHAUSTED_DETAIL
            | QUAD_EXHAUSTED_DETAIL
            | QAOA_EXHAUSTED_DETAIL
            | GROVER_EXHAUSTED_DETAIL
            | HUCKEL_EXHAUSTED_DETAIL,
          ) => QuantumError::Exhausted,
          Some(BUSY_DETAIL) => QuantumError::Busy,
          _ => QuantumError::Unavailable,
        }
      } else if status.is_client_error() {
        QuantumError::Refused
      } else {
        QuantumError::Unavailable
      };
      return Err(Failure(error, format!("HTTP {}", status.as_u16())));
    }
    let body = read_body(&mut response, max_body_bytes).await?;
    serde_json::from_slice(&body).map_err(|error| Failure(QuantumError::Invalid, error.to_string()))
  }
}

/// Reads a response body of at most `max_body_bytes`.
///
/// # Errors
///
/// Returns [`QuantumError::Invalid`] for an oversized body and [`QuantumError::Unavailable`] when
/// the connection fails while reading.
async fn read_body(response: &mut Response, max_body_bytes: usize) -> Result<Vec<u8>, Failure> {
  let mut body = Vec::new();
  while let Some(chunk) = response
    .chunk()
    .await
    .map_err(|error| Failure(QuantumError::Unavailable, error.without_url().to_string()))?
  {
    if body.len() + chunk.len() > max_body_bytes {
      return Err(Failure(
        QuantumError::Invalid,
        format!("response body exceeds {max_body_bytes} bytes"),
      ));
    }
    body.extend_from_slice(&chunk);
  }
  Ok(body)
}

/// The sidecar's JSON error body for a rejected request.
#[derive(Deserialize)]
struct Rejection {
  detail: String,
}

/// The `detail` of the sidecar's JSON error `body`, if it is one.
fn detail(body: &[u8]) -> Option<String> {
  serde_json::from_slice::<Rejection>(body)
    .ok()
    .map(|rejection| rejection.detail)
}

/// A failed request: the client-safe error and a diagnostic detail for the operator log.
struct Failure(QuantumError, String);

/// Why a [`QuantumClient`] cannot be configured.
#[derive(Debug)]
pub enum ClientError {
  /// The sidecar URL is not an `http` or `https` URL with a host and no query or fragment.
  Url,
  /// The HTTP client could not be built.
  Http(reqwest::Error),
}

impl fmt::Display for ClientError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::Url => f.write_str(
        "the quantum sidecar URL must be an http or https URL with a host and no query or fragment",
      ),
      Self::Http(_) => f.write_str("the quantum sidecar HTTP client could not be built"),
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
mod tests;
