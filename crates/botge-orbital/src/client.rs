//! Bounded HTTP client for the orbital sidecar's `POST /v1/rollout`.

use core::{error::Error, fmt};
use std::time::Duration;

use reqwest::{Response, Url, redirect::Policy};
use serde::{Serialize, de::DeserializeOwned};
use tokio::sync::Semaphore;

use crate::{OrbitalError, OrbitalRolloutRequest, OrbitalRolloutResponse, Secret};

/// Whole-request deadline for one `LogH` rollout.
const TIMEOUT: Duration = Duration::from_secs(25);

/// Maximum concurrent requests allowed against the orbital sidecar.
const MAX_IN_FLIGHT: usize = 4;

/// Maximum JSON body size accepted (2 MiB animated WebP base64 stays under 4 MiB).
const MAX_BODY_BYTES: usize = 4 * 1024 * 1024;

/// Posts chaotic three-body rollouts to the `FastAPI` sidecar without fallback.
#[derive(Debug)]
pub struct OrbitalClient {
  http: reqwest::Client,
  rollout: Url,
  secret: Option<Secret>,
  in_flight: Semaphore,
}

impl OrbitalClient {
  /// Targets `v1/rollout` under `base`'s path with a 25-second deadline and no redirects.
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
    let usable = matches!(base.scheme(), "http" | "https")
      && base.query().is_none()
      && base.fragment().is_none();
    let rollout = directory
      .join("v1/rollout")
      .ok()
      .filter(|_| usable)
      .ok_or(ClientError::Url)?;
    let http = reqwest::Client::builder()
      .timeout(timeout)
      .redirect(Policy::none())
      .user_agent("Botge")
      .build()
      .map_err(ClientError::Http)?;
    Ok(Self {
      http,
      rollout,
      secret,
      in_flight: Semaphore::new(MAX_IN_FLIGHT),
    })
  }

  /// Runs `request` on the orbital sidecar and returns the strictly decoded response.
  ///
  /// # Errors
  ///
  /// Returns [`OrbitalError::Busy`] when concurrency is saturated, [`OrbitalError::Refused`] for
  /// 4xx responses, [`OrbitalError::Unavailable`] for transport, timeout, or 5xx errors, and
  /// [`OrbitalError::Invalid`] for oversized or malformed JSON bodies.
  pub async fn rollout(
    &self,
    request: &OrbitalRolloutRequest,
  ) -> Result<OrbitalRolloutResponse, OrbitalError> {
    let Ok(_permit) = self.in_flight.try_acquire() else {
      return Err(OrbitalError::Busy);
    };
    self
      .send(&self.rollout, request)
      .await
      .map_err(|Failure(error, detail)| {
        tracing::warn!(outcome = error.label(), %detail, message = "orbital sidecar request failed");
        error
      })
  }

  /// Sends one rollout request and decodes the JSON response.
  ///
  /// # Errors
  ///
  /// Returns client-safe [`OrbitalError`] variants wrapped with operator log details.
  async fn send<Q: Serialize + Sync, R: DeserializeOwned>(
    &self,
    endpoint: &Url,
    request: &Q,
  ) -> Result<R, Failure> {
    let mut builder = self.http.post(endpoint.clone()).json(request);
    if let Some(secret) = &self.secret {
      builder = builder.bearer_auth(secret.expose());
    }
    let unavailable =
      |error: reqwest::Error| Failure(OrbitalError::Unavailable, error.without_url().to_string());
    let mut response = builder.send().await.map_err(unavailable)?;
    let status = response.status();
    if !status.is_success() {
      let error = if status.is_client_error() {
        OrbitalError::Refused
      } else {
        OrbitalError::Unavailable
      };
      return Err(Failure(error, format!("HTTP {}", status.as_u16())));
    }
    let body = read_body(&mut response).await?;
    serde_json::from_slice(&body).map_err(|error| Failure(OrbitalError::Invalid, error.to_string()))
  }
}

/// Reads a response body up to [`MAX_BODY_BYTES`].
///
/// # Errors
///
/// Returns [`OrbitalError::Invalid`] if the body exceeds [`MAX_BODY_BYTES`], or
/// [`OrbitalError::Unavailable`] if reading fails.
async fn read_body(response: &mut Response) -> Result<Vec<u8>, Failure> {
  let mut body = Vec::new();
  while let Some(chunk) = response
    .chunk()
    .await
    .map_err(|error| Failure(OrbitalError::Unavailable, error.without_url().to_string()))?
  {
    if body.len() + chunk.len() > MAX_BODY_BYTES {
      return Err(Failure(
        OrbitalError::Invalid,
        format!("response body exceeds {MAX_BODY_BYTES} bytes"),
      ));
    }
    body.extend_from_slice(&chunk);
  }
  Ok(body)
}

struct Failure(OrbitalError, String);

/// Why an [`OrbitalClient`] could not be configured.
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
        "the orbital sidecar URL must be an http or https URL with a host and no query or fragment",
      ),
      Self::Http(_) => f.write_str("the orbital sidecar HTTP client could not be built"),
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
