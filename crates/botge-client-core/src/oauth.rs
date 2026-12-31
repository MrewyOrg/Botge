//! `OAuth2` PKCE helpers, token parsers, and session renewal state machine.

use std::fmt;

use serde::{Deserialize, Serialize};
use url::Url;

use crate::wire::{ApiError, ApiErrorBody, ApiErrorKind, OAUTH_EXPIRY_MARGIN_SECS, map_http_error};

/// Only Discord `OAuth2` scope requested by Botge companion clients.
pub const OAUTH_SCOPE: &str = "identify";
/// Discord `OAuth2` authorization page endpoint.
pub const DISCORD_AUTHORIZE_ENDPOINT: &str = "https://discord.com/oauth2/authorize";
/// Discord `OAuth2` token exchange and refresh endpoint.
pub const DISCORD_TOKEN_ENDPOINT: &str = "https://discord.com/api/v10/oauth2/token";
/// Discord `OAuth2` token revocation endpoint.
pub const DISCORD_REVOKE_ENDPOINT: &str = "https://discord.com/api/v10/oauth2/token/revoke";
/// Maximum accepted OAuth token lifetime in seconds (365 days).
pub const MAX_EXPIRES_IN_SECS: u64 = 365 * 24 * 60 * 60;
/// Maximum authorization code byte length accepted from an OAuth redirect.
const MAX_AUTH_CODE_BYTES: usize = 512;

/// Discord `OAuth2` token bundle with redacted `Debug` formatting.
#[derive(Clone, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct OAuthTokens {
  /// Bearer access token.
  pub access_token: String,
  /// Optional refresh token.
  pub refresh_token: Option<String>,
  /// Unix timestamp in seconds when `access_token` expires.
  pub expires_at: u64,
  /// Space-separated granted scopes.
  pub scope: String,
}

impl OAuthTokens {
  /// Returns `true` when the token is expired or within `margin_secs` of expiration.
  #[must_use]
  pub const fn is_expiring(&self, now_secs: u64, margin_secs: u64) -> bool {
    self.expires_at.saturating_sub(now_secs) <= margin_secs
  }
}

impl fmt::Debug for OAuthTokens {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("OAuthTokens")
      .field("access_token", &"[REDACTED]")
      .field(
        "refresh_token",
        &self.refresh_token.as_ref().map(|_tok| "[REDACTED]"),
      )
      .field("expires_at", &self.expires_at)
      .field("scope", &self.scope)
      .finish()
  }
}

/// Short-lived Activity access token with redacted `Debug` formatting.
#[derive(Clone, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ActivityAccessToken {
  /// Bearer token returned by `/botge-api/auth`.
  pub value: String,
  /// Expiration timestamp in milliseconds (already reduced by the 30-second renewal margin).
  pub expires_at_ms: u64,
}

impl ActivityAccessToken {
  /// Returns `true` when the token is still ahead of `now_ms`.
  #[must_use]
  pub const fn is_valid(&self, now_ms: u64) -> bool {
    self.expires_at_ms > now_ms
  }
}

impl fmt::Debug for ActivityAccessToken {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("ActivityAccessToken")
      .field("value", &"[REDACTED]")
      .field("expires_at_ms", &self.expires_at_ms)
      .finish()
  }
}

/// Failure category returned when decoding a Discord OAuth token endpoint response.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", content = "message", rename_all = "snake_case")]
pub enum TokenError {
  /// Discord rejected the credentials (`invalid_grant`, HTTP 400/401, or other 4xx).
  Rejected(String),
  /// Discord rate-limited the request (HTTP 429).
  RateLimited(String),
  /// Discord OAuth service returned a 5xx server error.
  Unavailable(String),
  /// Response payload was malformed or omitted required fields.
  Malformed(String),
}

impl fmt::Display for TokenError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::Rejected(msg)
      | Self::RateLimited(msg)
      | Self::Unavailable(msg)
      | Self::Malformed(msg) => f.write_str(msg),
    }
  }
}

impl std::error::Error for TokenError {}

/// Failure category returned when validating an OAuth authorization callback URL.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", content = "message", rename_all = "snake_case")]
pub enum OAuthCallbackError {
  /// Redirect URL could not be parsed or mismatched the expected redirect target.
  InvalidUrl(String),
  /// User or provider denied authorization (`?error=...`).
  Denied(String),
  /// Callback `state` parameter was missing or did not match the expected state.
  StateMismatch,
  /// Callback omitted `code` or returned an empty/oversized code.
  MissingCode,
}

impl fmt::Display for OAuthCallbackError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::InvalidUrl(msg) => f.write_str(msg),
      Self::Denied(err) => write!(f, "Discord authorization denied: {err}"),
      Self::StateMismatch => f.write_str("OAuth callback state mismatch."),
      Self::MissingCode => f.write_str("OAuth callback omitted a valid authorization code."),
    }
  }
}

impl std::error::Error for OAuthCallbackError {}

/// Raw JSON body returned by Discord's `/oauth2/token` endpoint.
#[derive(Deserialize)]
struct DiscordTokenPayload {
  access_token: Option<String>,
  refresh_token: Option<String>,
  expires_in: Option<u64>,
  scope: Option<String>,
  error: Option<String>,
}

/// Raw JSON body returned by Activity `/botge-api/auth`.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct ActivityTokenPayload {
  access_token: Option<String>,
  expires_in: Option<f64>,
  message: Option<String>,
}

/// Parses a Discord `/oauth2/token` HTTP response into [`OAuthTokens`].
///
/// # Errors
///
/// Returns [`TokenError`] for non-2xx HTTP statuses, malformed JSON, blank `access_token`, or
/// zero `expires_in`.
pub fn parse_discord_token_response(
  status: u16,
  body: &str,
  now_secs: u64,
) -> Result<OAuthTokens, TokenError> {
  if status == 429 {
    return Err(TokenError::RateLimited(
      "Discord rate-limited the login request. Try again shortly.".to_owned(),
    ));
  }
  if (400..500).contains(&status) {
    let detail = serde_json::from_str::<DiscordTokenPayload>(body)
      .ok()
      .and_then(|p| p.error)
      .map_or_else(
        || format!("Discord rejected the login request (HTTP {status})."),
        |code| format!("Discord rejected the login request ({code})."),
      );
    return Err(TokenError::Rejected(detail));
  }
  if !(200..300).contains(&status) {
    return Err(TokenError::Unavailable(format!(
      "Discord OAuth service is unavailable (HTTP {status})."
    )));
  }

  let parsed: DiscordTokenPayload = serde_json::from_str(body)
    .map_err(|_err| TokenError::Malformed("Malformed Discord OAuth token response.".to_owned()))?;
  let access_token = parsed
    .access_token
    .filter(|tok| !tok.trim().is_empty())
    .ok_or_else(|| {
      TokenError::Malformed("Discord OAuth token response omitted access_token.".to_owned())
    })?;
  let expires_in = parsed.expires_in.filter(|&secs| secs > 0).ok_or_else(|| {
    TokenError::Malformed("Discord OAuth token response omitted a valid expires_in.".to_owned())
  })?;
  let clamped = expires_in.min(MAX_EXPIRES_IN_SECS);
  let scope = parsed
    .scope
    .filter(|s| !s.trim().is_empty())
    .unwrap_or_else(|| OAUTH_SCOPE.to_owned());
  let refresh_token = parsed.refresh_token.filter(|tok| !tok.is_empty());

  Ok(OAuthTokens {
    access_token,
    refresh_token,
    expires_at: now_secs.saturating_add(clamped),
    scope,
  })
}

/// Parses an Activity `/botge-api/auth` response into [`ActivityAccessToken`].
///
/// # Errors
///
/// Returns [`ApiError`] if the HTTP status is not 2xx or the JSON payload omits a valid
/// `accessToken` or positive finite `expiresIn`.
pub fn parse_activity_access_token(
  status: u16,
  body: &str,
  now_ms: u64,
) -> Result<ActivityAccessToken, ApiError> {
  if !(200..300).contains(&status) {
    let err = map_http_error(status, body.as_bytes());
    if serde_json::from_slice::<ApiErrorBody>(body.as_bytes())
      .ok()
      .is_none_or(|b| b.message.trim().is_empty())
    {
      return Err(ApiError::new(
        err.kind,
        "Could not authorize Discord. Reopen the Activity.",
      ));
    }
    return Err(err);
  }
  let parsed: ActivityTokenPayload = serde_json::from_str(body).map_err(|_err| {
    ApiError::new(
      ApiErrorKind::Malformed,
      "Could not authorize Discord. Reopen the Activity.",
    )
  })?;
  let Some(value) = parsed.access_token.filter(|tok| !tok.is_empty()) else {
    return Err(ApiError::new(
      ApiErrorKind::Malformed,
      parsed
        .message
        .unwrap_or_else(|| "Could not authorize Discord. Reopen the Activity.".to_owned()),
    ));
  };
  let Some(expires_in) = parsed
    .expires_in
    .filter(|secs| secs.is_finite() && *secs > 0.0)
  else {
    return Err(ApiError::new(
      ApiErrorKind::Malformed,
      parsed
        .message
        .unwrap_or_else(|| "Could not authorize Discord. Reopen the Activity.".to_owned()),
    ));
  };
  let margin = f64::from(u32::try_from(OAUTH_EXPIRY_MARGIN_SECS).unwrap_or(30));
  let valid_ms_f64 = ((expires_in - margin).max(0.0) * 1000.0).floor();
  #[expect(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "valid_ms_f64 is finite, floored, non-negative, and bounded below u64::MAX"
  )]
  let valid_ms = if valid_ms_f64 >= 1.0e18 {
    MAX_EXPIRES_IN_SECS.saturating_mul(1000)
  } else {
    valid_ms_f64 as u64
  };
  Ok(ActivityAccessToken {
    value,
    expires_at_ms: now_ms.saturating_add(valid_ms),
  })
}

/// Encodes `bytes` as unpadded base64url (RFC 4648 Section 5).
#[must_use]
pub fn base64url_no_pad(bytes: &[u8]) -> String {
  const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
  let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
  for chunk in bytes.chunks(3) {
    let b0 = chunk.first().copied().unwrap_or(0);
    let b1 = chunk.get(1).copied().unwrap_or(0);
    let b2 = chunk.get(2).copied().unwrap_or(0);
    let n = (u32::from(b0) << 16) | (u32::from(b1) << 8) | u32::from(b2);
    for (shift, min_len) in [(18_u32, 1_usize), (12, 1), (6, 2), (0, 3)] {
      if chunk.len() >= min_len {
        let ch = TABLE
          .get(((n >> shift) & 0x3f) as usize)
          .copied()
          .unwrap_or(b'A');
        out.push(char::from(ch));
      }
    }
  }
  out
}

/// Constant-time string comparison.
#[must_use]
pub fn constant_time_eq(left: &str, right: &str) -> bool {
  let left_bytes = left.as_bytes();
  let right_bytes = right.as_bytes();
  if left_bytes.len() != right_bytes.len() {
    return false;
  }
  let mut diff = 0_u8;
  for (a, b) in left_bytes.iter().zip(right_bytes.iter()) {
    diff |= a ^ b;
  }
  diff == 0
}

/// Builds a Discord `OAuth2` PKCE authorization URL.
///
/// # Errors
///
/// Returns [`OAuthCallbackError::InvalidUrl`] if `authorize_endpoint` cannot be parsed.
pub fn build_authorize_url(
  authorize_endpoint: &str,
  client_id: &str,
  redirect_uri: &str,
  code_challenge: &str,
  state: &str,
) -> Result<String, OAuthCallbackError> {
  let mut url = Url::parse(authorize_endpoint)
    .map_err(|_err| OAuthCallbackError::InvalidUrl("Invalid authorize URL.".to_owned()))?;
  url
    .query_pairs_mut()
    .append_pair("response_type", "code")
    .append_pair("client_id", client_id)
    .append_pair("scope", OAUTH_SCOPE)
    .append_pair("redirect_uri", redirect_uri)
    .append_pair("code_challenge", code_challenge)
    .append_pair("code_challenge_method", "S256")
    .append_pair("state", state);
  Ok(url.into())
}

/// Builds the form key-value pairs for authorization-code token exchange.
#[must_use]
pub fn build_token_exchange_form(
  client_id: &str,
  code: &str,
  redirect_uri: &str,
  code_verifier: &str,
) -> Vec<(&'static str, String)> {
  vec![
    ("client_id", client_id.to_owned()),
    ("grant_type", "authorization_code".to_owned()),
    ("code", code.to_owned()),
    ("redirect_uri", redirect_uri.to_owned()),
    ("code_verifier", code_verifier.to_owned()),
  ]
}

/// Builds the form key-value pairs for refresh-token renewal.
#[must_use]
pub fn build_refresh_form(client_id: &str, refresh_token: &str) -> Vec<(&'static str, String)> {
  vec![
    ("client_id", client_id.to_owned()),
    ("grant_type", "refresh_token".to_owned()),
    ("refresh_token", refresh_token.to_owned()),
  ]
}

/// Builds the form key-value pairs for token revocation on sign-out.
#[must_use]
pub fn build_revoke_form(client_id: &str, access_token: &str) -> Vec<(&'static str, String)> {
  vec![
    ("client_id", client_id.to_owned()),
    ("token", access_token.to_owned()),
    ("token_type_hint", "access_token".to_owned()),
  ]
}

/// Validates a Discord OAuth redirect URL against `expected_state` and extracts the code.
///
/// # Errors
///
/// Returns [`OAuthCallbackError`] if `redirect_url` is malformed, `state` does not match,
/// Discord returned an `error` parameter, or `code` is missing/empty/oversized.
pub fn validate_oauth_callback(
  redirect_url: &str,
  expected_state: &str,
) -> Result<String, OAuthCallbackError> {
  let url = Url::parse(redirect_url)
    .map_err(|_err| OAuthCallbackError::InvalidUrl("Invalid OAuth callback URL.".to_owned()))?;
  extract_callback_code(&url, expected_state)
}

/// Validates a Discord OAuth redirect URL against both `expected_redirect` and `expected_state`.
///
/// # Errors
///
/// Returns [`OAuthCallbackError`] if the scheme, host, port, or path differs from
/// `expected_redirect`, or if `validate_oauth_callback` rules fail.
pub fn validate_oauth_callback_with_redirect(
  redirect_url: &str,
  expected_redirect: &str,
  expected_state: &str,
) -> Result<String, OAuthCallbackError> {
  let callback = Url::parse(redirect_url)
    .map_err(|_err| OAuthCallbackError::InvalidUrl("Invalid OAuth callback URL.".to_owned()))?;
  let expected = Url::parse(expected_redirect).map_err(|_err| {
    OAuthCallbackError::InvalidUrl("Invalid expected OAuth redirect URI.".to_owned())
  })?;
  if callback.scheme() != expected.scheme()
    || callback.host_str() != expected.host_str()
    || callback.port_or_known_default() != expected.port_or_known_default()
    || callback.path() != expected.path()
  {
    return Err(OAuthCallbackError::InvalidUrl(
      "Callback URL does not match the registered redirect URI.".to_owned(),
    ));
  }
  extract_callback_code(&callback, expected_state)
}

/// Extracts and validates the `state`, optional `error`, and `code` query parameters.
///
/// # Errors
///
/// Returns [`OAuthCallbackError`] on state mismatch, provider denial, or missing/oversized code.
fn extract_callback_code(url: &Url, expected_state: &str) -> Result<String, OAuthCallbackError> {
  let mut state = None;
  let mut code = None;
  let mut error = None;
  let mut error_description = None;
  for (key, value) in url.query_pairs() {
    match key.as_ref() {
      "state" => state = Some(value.into_owned()),
      "code" => code = Some(value.into_owned()),
      "error" => error = Some(value.into_owned()),
      "error_description" => error_description = Some(value.into_owned()),
      _ => {}
    }
  }
  let received_state = state.ok_or(OAuthCallbackError::StateMismatch)?;
  if !constant_time_eq(&received_state, expected_state) {
    return Err(OAuthCallbackError::StateMismatch);
  }
  if let Some(err) = error.filter(|val| !val.is_empty()) {
    let msg = match error_description.filter(|d| !d.is_empty()) {
      Some(desc) => format!("{err}: {desc}"),
      None => err,
    };
    return Err(OAuthCallbackError::Denied(msg));
  }
  let extracted = code.ok_or(OAuthCallbackError::MissingCode)?;
  if extracted.trim().is_empty() || extracted.len() > MAX_AUTH_CODE_BYTES {
    return Err(OAuthCallbackError::MissingCode);
  }
  Ok(extracted)
}

/// Internal authentication phase of [`AuthSessionReducer`].
#[derive(Clone, Debug, Eq, PartialEq)]
enum SessionPhase {
  /// No active tokens.
  SignedOut,
  /// Active tokens available.
  SignedIn(OAuthTokens),
  /// A single-flight refresh request is in progress.
  Renewing {
    /// Tokens that triggered the refresh.
    tokens: OAuthTokens,
    /// Number of callers waiting on the in-flight refresh.
    waiters: usize,
  },
}

/// Result of calling [`AuthSessionReducer::ensure_valid_token`].
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "action", rename_all = "snake_case")]
pub enum EnsureTokenOutcome {
  /// Existing token is valid and ready to use.
  Ready {
    /// Bearer access token.
    access_token: String,
  },
  /// Caller must run a refresh request using `refresh_token` for `epoch`.
  StartRefresh {
    /// Refresh token to send to Discord.
    refresh_token: String,
    /// Session epoch fencing the refresh against sign-out.
    epoch: u64,
  },
  /// Another caller already started a refresh for `epoch`; wait for it.
  AwaitInFlightRefresh {
    /// Session epoch of the in-flight refresh.
    epoch: u64,
    /// Total number of coalesced waiters.
    waiters: usize,
  },
  /// No valid or refreshable tokens exist; user must sign in again.
  NeedsSignIn,
}

/// Result of completing an in-flight token refresh.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RefreshCompletion {
  /// Refresh succeeded and replaced the session tokens.
  Applied(OAuthTokens),
  /// Session signed out or rotated while refresh was in flight; result discarded.
  DiscardedSignedOut,
}

/// Pure state machine coordinating single-flight token refresh, sign-out fencing, and single
/// `oauth_expired` retries.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AuthSessionReducer {
  phase: SessionPhase,
  epoch: u64,
  oauth_retry_used: bool,
  margin_secs: u64,
}

impl Default for AuthSessionReducer {
  fn default() -> Self {
    Self::new(OAUTH_EXPIRY_MARGIN_SECS)
  }
}

impl AuthSessionReducer {
  /// Creates an empty signed-out session reducer with `margin_secs` early-renewal window.
  #[must_use]
  pub const fn new(margin_secs: u64) -> Self {
    Self {
      phase: SessionPhase::SignedOut,
      epoch: 0,
      oauth_retry_used: false,
      margin_secs,
    }
  }

  /// Returns `true` when tokens are currently held.
  #[must_use]
  pub const fn is_signed_in(&self) -> bool {
    !matches!(self.phase, SessionPhase::SignedOut)
  }

  /// Returns the current session epoch.
  #[must_use]
  pub const fn epoch(&self) -> u64 {
    self.epoch
  }

  /// Returns the current tokens, if signed in.
  #[must_use]
  pub const fn tokens(&self) -> Option<&OAuthTokens> {
    match &self.phase {
      SessionPhase::SignedOut => None,
      SessionPhase::SignedIn(tokens) | SessionPhase::Renewing { tokens, .. } => Some(tokens),
    }
  }

  /// Installs fresh tokens on login or restore, incrementing the session epoch.
  pub fn sign_in(&mut self, tokens: OAuthTokens) {
    self.epoch = self.epoch.saturating_add(1);
    self.phase = SessionPhase::SignedIn(tokens);
    self.oauth_retry_used = false;
  }

  /// Clears stored tokens and increments the session epoch so in-flight refreshes are discarded.
  ///
  /// Returns the previous access token (if any) for best-effort revocation.
  pub fn sign_out(&mut self) -> Option<String> {
    let previous = self.tokens().map(|tok| tok.access_token.clone());
    self.epoch = self.epoch.saturating_add(1);
    self.phase = SessionPhase::SignedOut;
    self.oauth_retry_used = false;
    previous
  }

  /// Checks whether the current token is valid, or starts/coalesces a refresh.
  pub fn ensure_valid_token(&mut self, now_secs: u64) -> EnsureTokenOutcome {
    match &mut self.phase {
      SessionPhase::SignedOut => EnsureTokenOutcome::NeedsSignIn,
      SessionPhase::Renewing { waiters, .. } => {
        *waiters = waiters.saturating_add(1);
        EnsureTokenOutcome::AwaitInFlightRefresh {
          epoch: self.epoch,
          waiters: *waiters,
        }
      }
      SessionPhase::SignedIn(tokens) => {
        if !tokens.is_expiring(now_secs, self.margin_secs) {
          return EnsureTokenOutcome::Ready {
            access_token: tokens.access_token.clone(),
          };
        }
        let Some(refresh_token) = tokens.refresh_token.clone() else {
          self.sign_out();
          return EnsureTokenOutcome::NeedsSignIn;
        };
        let snapshot = tokens.clone();
        self.phase = SessionPhase::Renewing {
          tokens: snapshot,
          waiters: 0,
        };
        EnsureTokenOutcome::StartRefresh {
          refresh_token,
          epoch: self.epoch,
        }
      }
    }
  }

  /// Forces an immediate refresh after the API returned `401 oauth_expired`.
  pub fn force_refresh(&mut self) -> EnsureTokenOutcome {
    match &mut self.phase {
      SessionPhase::SignedOut => EnsureTokenOutcome::NeedsSignIn,
      SessionPhase::Renewing { waiters, .. } => {
        *waiters = waiters.saturating_add(1);
        EnsureTokenOutcome::AwaitInFlightRefresh {
          epoch: self.epoch,
          waiters: *waiters,
        }
      }
      SessionPhase::SignedIn(tokens) => {
        let Some(refresh_token) = tokens.refresh_token.clone() else {
          self.sign_out();
          return EnsureTokenOutcome::NeedsSignIn;
        };
        let snapshot = tokens.clone();
        self.phase = SessionPhase::Renewing {
          tokens: snapshot,
          waiters: 0,
        };
        EnsureTokenOutcome::StartRefresh {
          refresh_token,
          epoch: self.epoch,
        }
      }
    }
  }

  /// Completes an in-flight refresh. Sign-out wins if `epoch` no longer matches.
  pub fn complete_refresh(&mut self, epoch: u64, new_tokens: OAuthTokens) -> RefreshCompletion {
    if epoch != self.epoch || matches!(self.phase, SessionPhase::SignedOut) {
      return RefreshCompletion::DiscardedSignedOut;
    }
    self.phase = SessionPhase::SignedIn(new_tokens.clone());
    self.oauth_retry_used = false;
    RefreshCompletion::Applied(new_tokens)
  }

  /// Handles a failed in-flight refresh. Returns `true` when the failure signed the user out.
  pub fn fail_refresh(&mut self, epoch: u64, rejected: bool) -> bool {
    if epoch != self.epoch {
      return false;
    }
    match &self.phase {
      SessionPhase::Renewing { tokens, .. } => {
        if rejected {
          self.sign_out();
          true
        } else {
          self.phase = SessionPhase::SignedIn(tokens.clone());
          false
        }
      }
      SessionPhase::SignedOut | SessionPhase::SignedIn(_) => false,
    }
  }

  /// Grants at most one retry per issued token when `/app/v1` responds with `oauth_expired`.
  pub const fn should_retry_oauth_expired(&mut self) -> bool {
    if !self.is_signed_in() || self.oauth_retry_used {
      return false;
    }
    self.oauth_retry_used = true;
    true
  }
}
