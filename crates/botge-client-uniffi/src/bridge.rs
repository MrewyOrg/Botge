//! Pure-safe bridge between `botge_client_core` and the `UniFFI` ABI layer.

#![forbid(unsafe_code)]

use std::{
  collections::BTreeSet,
  fmt,
  sync::{Mutex, PoisonError},
};

use botge_client_core::{
  catalog_sync::{
    BatchSummary, CatalogSyncState, WatchEventInput, WatchReducer, WatchStatus, WatchTransition,
    socket_ws_url, watch_delay_ms, watch_delay_secs, watch_ws_url,
  },
  discovery::{
    CatalogParseMode, CdnOrigin, DiscoveryCache, DiscoveryCacheKey, DiscoveryEmote, DiscoveryMode,
    DiscoveryPage, EmoteFilter, build_discovery_request, parse_catalog_snapshot,
    parse_server_catalog, parse_seventv_page, read_discovery_tags,
    resolve_discovery_against_catalog, synthetic_tags,
  },
  guess::{
    GuessEffect, GuessState, MatchResult, format_hint_slots, limited_guess, reconnect_delay_ms,
  },
  oauth::{
    ActivityAccessToken, AuthSessionReducer, EnsureTokenOutcome, OAuthCallbackError, OAuthTokens,
    RefreshCompletion, TokenError, base64url_no_pad, build_authorize_url, build_refresh_form,
    build_revoke_form, build_token_exchange_form, constant_time_eq, parse_activity_access_token,
    parse_discord_token_response, validate_oauth_callback, validate_oauth_callback_with_redirect,
  },
  validation::{
    CdnUrlPolicy, GameRoomCode, NormalizedUrl, ROOM_CODE_LENGTH, ServerUrlPolicy, ValidationError,
    border_css_hex, discord_id, is_compose_token, is_valid_bearer_token, is_valid_game_image_token,
    is_valid_seventv_id, normalize_api_base_url, normalize_border_hex, parse_seventv_emote_url,
    resolve_cdn_image_url, validate_snowflake,
  },
  wire::{
    ApiError, ApiErrorKind, CatalogEmote, CatalogPage, EmoteChange, GameMessage, GamePhase,
    GameSnapshot, map_http_error,
  },
};
use serde::{Deserialize, Serialize};
use serde_json::Value;

/// Failure category for [`BridgeError::Token`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BridgeTokenErrorKind {
  /// Discord rejected the credentials (`invalid_grant`, HTTP 400/401, or other 4xx).
  Rejected,
  /// Discord rate-limited the request (HTTP 429).
  RateLimited,
  /// Discord OAuth service returned a 5xx server error.
  Unavailable,
  /// Response payload was malformed or omitted required fields.
  Malformed,
}

/// Failure category for [`BridgeError::OAuthCallback`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BridgeOAuthCallbackErrorKind {
  /// Redirect URL could not be parsed or mismatched the expected redirect target.
  InvalidUrl,
  /// User or provider denied authorization (`?error=...`).
  Denied,
  /// Callback `state` parameter was missing or did not match the expected state.
  StateMismatch,
  /// Callback omitted `code` or returned an empty/oversized code.
  MissingCode,
}

/// Error returned by pure-safe bridge functions before `UniFFI` FFI mapping.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BridgeError {
  /// Input validation failed.
  Validation {
    /// User-facing validation error message.
    detail: String,
  },
  /// Response or input payload was malformed.
  Malformed {
    /// User-facing error message.
    detail: String,
  },
  /// `/app/v1` API error.
  Api {
    /// Categorized error kind.
    kind: ApiErrorKind,
    /// User-facing error message.
    detail: String,
  },
  /// Discord OAuth token endpoint error.
  Token {
    /// Token error kind.
    kind: BridgeTokenErrorKind,
    /// User-facing error message.
    detail: String,
  },
  /// OAuth callback validation error.
  OAuthCallback {
    /// Callback error kind.
    kind: BridgeOAuthCallbackErrorKind,
    /// User-facing error message.
    detail: String,
  },
}

impl fmt::Display for BridgeError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::Validation { detail }
      | Self::Malformed { detail }
      | Self::Api { detail, .. }
      | Self::Token { detail, .. }
      | Self::OAuthCallback { detail, .. } => f.write_str(detail),
    }
  }
}

impl std::error::Error for BridgeError {}

impl From<ValidationError> for BridgeError {
  fn from(err: ValidationError) -> Self {
    Self::Validation {
      detail: err.message,
    }
  }
}

impl From<ApiError> for BridgeError {
  fn from(err: ApiError) -> Self {
    Self::Api {
      kind: err.kind,
      detail: err.message,
    }
  }
}

impl From<TokenError> for BridgeError {
  fn from(err: TokenError) -> Self {
    let kind = match &err {
      TokenError::Rejected(_) => BridgeTokenErrorKind::Rejected,
      TokenError::RateLimited(_) => BridgeTokenErrorKind::RateLimited,
      TokenError::Unavailable(_) => BridgeTokenErrorKind::Unavailable,
      TokenError::Malformed(_) => BridgeTokenErrorKind::Malformed,
    };
    Self::Token {
      kind,
      detail: err.to_string(),
    }
  }
}

impl From<OAuthCallbackError> for BridgeError {
  fn from(err: OAuthCallbackError) -> Self {
    let kind = match &err {
      OAuthCallbackError::InvalidUrl(_) => BridgeOAuthCallbackErrorKind::InvalidUrl,
      OAuthCallbackError::Denied(_) => BridgeOAuthCallbackErrorKind::Denied,
      OAuthCallbackError::StateMismatch => BridgeOAuthCallbackErrorKind::StateMismatch,
      OAuthCallbackError::MissingCode => BridgeOAuthCallbackErrorKind::MissingCode,
    };
    Self::OAuthCallback {
      kind,
      detail: err.to_string(),
    }
  }
}

/// Outcome of decoding a `/app/v1/catalog` payload.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ServerCatalogOutcome {
  /// Validated catalog page.
  Catalog(CatalogPage),
  /// Server message without an `emotes` array.
  Message(String),
}

/// Summary of parsed `/app/v1/emotes/batch` changes filtered by requested IDs.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParsedEmoteChanges {
  /// Distinct succeeded emote IDs matching the requested list.
  pub succeeded: Vec<String>,
  /// First error message reported by a failed entry, or empty if none.
  pub failure: String,
}

/// Normalized Guess room code components.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RoomCodeParts {
  /// Normalized uppercase room code without `app-`.
  pub code: String,
  /// Server-side instance ID (`app-<code>`).
  pub instance_id: String,
}

/// Decodes a JSON wire response into `T`.
///
/// # Errors
///
/// Returns [`BridgeError::Malformed`] if `raw` cannot be deserialized as `T`.
pub fn decode_wire<T: for<'de> Deserialize<'de>>(raw: &str, label: &str) -> Result<T, BridgeError> {
  serde_json::from_str::<T>(raw).map_err(|_err| BridgeError::Malformed {
    detail: format!("Malformed Botge {label} response."),
  })
}

/// Encodes a wire request or command struct into JSON.
///
/// # Errors
///
/// Returns [`BridgeError::Malformed`] if serialization fails.
pub fn encode_wire<T: Serialize>(value: &T, label: &str) -> Result<String, BridgeError> {
  serde_json::to_string(value).map_err(|_err| BridgeError::Malformed {
    detail: format!("Could not encode Botge {label} payload."),
  })
}

/// Maps a non-success HTTP status and optional JSON error body to [`ApiError`].
#[must_use]
pub fn map_http_error_bytes(status: u16, body: &[u8]) -> ApiError {
  map_http_error(status, body)
}

/// Validates a `POST /app/v1/emotes/batch` array against `requested_ids`.
///
/// # Errors
///
/// Returns [`BridgeError::Malformed`] if `raw` is not a JSON array.
pub fn parse_emote_changes_list(
  raw: &str,
  requested_ids: &[String],
) -> Result<ParsedEmoteChanges, BridgeError> {
  let items = serde_json::from_str::<Vec<Value>>(raw).map_err(|_err| BridgeError::Malformed {
    detail: "Invalid bulk emote response.".to_owned(),
  })?;
  let id_set: BTreeSet<&str> = requested_ids.iter().map(String::as_str).collect();
  let mut succeeded = Vec::new();
  let mut failure = String::new();
  for entry in items {
    let Some(obj) = entry.as_object() else {
      continue;
    };
    let Some(emote_id) = obj.get("emoteId").and_then(Value::as_str) else {
      continue;
    };
    if !id_set.contains(emote_id) {
      continue;
    }
    if obj.get("ok").and_then(Value::as_bool) == Some(true) {
      if !succeeded.iter().any(|existing| existing == emote_id) {
        succeeded.push(emote_id.to_owned());
      }
    } else if failure.is_empty()
      && let Some(msg) = obj.get("message").and_then(Value::as_str)
    {
      msg.clone_into(&mut failure);
    }
  }
  Ok(ParsedEmoteChanges { succeeded, failure })
}

/// Validates a 7TV emote or set ID.
#[must_use]
pub fn valid_seventv_id(id: &str) -> bool {
  is_valid_seventv_id(id)
}

/// Extracts a validated 7TV emote ID from a `https://7tv.app/emotes/<id>` URL.
#[must_use]
pub fn seventv_emote_url_id(raw: &str) -> Option<String> {
  parse_seventv_emote_url(raw)
}

/// Validates a Discord numeric snowflake string.
///
/// # Errors
///
/// Returns [`BridgeError::Validation`] if the snowflake is empty or invalid.
pub fn validate_snowflake_bridge(raw: &str, label: &str) -> Result<String, BridgeError> {
  validate_snowflake(raw, label).map_err(BridgeError::from)
}

/// Parses a Discord ID in canonical non-zero decimal form.
#[must_use]
pub fn parse_discord_id(raw: &str) -> Option<u64> {
  discord_id(raw)
}

/// Validates a bearer token against Botge's accepted character and length rules.
#[must_use]
pub fn valid_bearer_token(raw: &str) -> bool {
  is_valid_bearer_token(raw)
}

/// Validates and normalizes a Botge server base URL under `policy`.
///
/// # Errors
///
/// Returns [`BridgeError::Validation`] if the URL is empty, malformed, or violates `policy`.
pub fn normalize_api_base_url_bridge(
  raw: &str,
  policy: ServerUrlPolicy,
) -> Result<NormalizedUrl, BridgeError> {
  normalize_api_base_url(raw, policy).map_err(BridgeError::from)
}

/// Normalizes a hex border color input.
///
/// # Errors
///
/// Returns [`BridgeError::Validation`] if `raw` is neither blank nor six hex digits.
pub fn normalize_border_hex_bridge(raw: &str) -> Result<String, BridgeError> {
  normalize_border_hex(raw).map_err(BridgeError::from)
}

/// Converts a border hex color into CSS `#rrggbb`, or `None` when empty or invalid.
#[must_use]
pub fn border_css_hex_bridge(server_hex: &str) -> Option<String> {
  border_css_hex(server_hex)
}

/// Returns `true` when `token` is eligible as a `/emote-compose` token.
#[must_use]
pub fn compose_token_valid(token: &str) -> bool {
  is_compose_token(token)
}

/// Returns `true` when `token` is a valid round-image token.
#[must_use]
pub fn game_image_token_valid(token: &str) -> bool {
  is_valid_game_image_token(token)
}

/// Resolves a `/7tv-cdn/...` path under `policy`.
#[must_use]
pub fn resolve_cdn_image_url_bridge(
  path: &str,
  policy: CdnUrlPolicy,
  animated: bool,
) -> Option<String> {
  resolve_cdn_image_url(path, policy, animated)
}

/// Parses a Guess room code into normalized code and `app-<code>` instance ID.
#[must_use]
pub fn parse_game_room_code_bridge(raw: &str) -> Option<RoomCodeParts> {
  GameRoomCode::parse(raw).map(|room| RoomCodeParts {
    code: room.code().to_owned(),
    instance_id: room.instance_id(),
  })
}

/// Derives a 6-character Guess room code from 6 random bytes.
///
/// # Errors
///
/// Returns [`BridgeError::Validation`] if `bytes.len() != 6`.
pub fn room_code_from_random_bytes_bridge(bytes: &[u8]) -> Result<RoomCodeParts, BridgeError> {
  let Ok(fixed) = <[u8; ROOM_CODE_LENGTH]>::try_from(bytes) else {
    return Err(BridgeError::Validation {
      detail: "Expected exactly 6 random bytes.".to_owned(),
    });
  };
  let room = GameRoomCode::from_random_bytes(fixed);
  Ok(RoomCodeParts {
    code: room.code().to_owned(),
    instance_id: room.instance_id(),
  })
}

/// Parses a Discord `/oauth2/token` HTTP response.
///
/// # Errors
///
/// Returns [`BridgeError::Token`] for non-2xx responses or malformed JSON.
pub fn parse_discord_token_response_bridge(
  status: u16,
  body: &str,
  now_secs: u64,
) -> Result<OAuthTokens, BridgeError> {
  parse_discord_token_response(status, body, now_secs).map_err(BridgeError::from)
}

/// Parses an Activity `/botge-api/auth` HTTP response.
///
/// # Errors
///
/// Returns [`BridgeError::Api`] for non-2xx responses or malformed JSON.
pub fn parse_activity_access_token_bridge(
  status: u16,
  body: &str,
  now_ms: u64,
) -> Result<ActivityAccessToken, BridgeError> {
  parse_activity_access_token(status, body, now_ms).map_err(BridgeError::from)
}

/// Encodes `bytes` as unpadded base64url.
#[must_use]
pub fn encode_base64url_no_pad(bytes: &[u8]) -> String {
  base64url_no_pad(bytes)
}

/// Constant-time string comparison.
#[must_use]
pub fn constant_time_str_eq(left: &str, right: &str) -> bool {
  constant_time_eq(left, right)
}

/// Checks whether a token expiring at `expires_at` is expiring at `now_secs` within `margin_secs`.
#[must_use]
pub fn token_expiring(expires_at: u64, now_secs: u64, margin_secs: u64) -> bool {
  OAuthTokens {
    access_token: String::new(),
    refresh_token: None,
    expires_at,
    scope: String::new(),
  }
  .is_expiring(now_secs, margin_secs)
}

/// Builds a Discord `OAuth2` PKCE authorization URL.
///
/// # Errors
///
/// Returns [`BridgeError::OAuthCallback`] if `authorize_endpoint` is invalid.
pub fn build_authorize_url_bridge(
  authorize_endpoint: &str,
  client_id: &str,
  redirect_uri: &str,
  code_challenge: &str,
  state: &str,
) -> Result<String, BridgeError> {
  build_authorize_url(
    authorize_endpoint,
    client_id,
    redirect_uri,
    code_challenge,
    state,
  )
  .map_err(BridgeError::from)
}

/// Builds key-value form pairs for authorization-code token exchange.
#[must_use]
pub fn build_token_exchange_form_bridge(
  client_id: &str,
  code: &str,
  redirect_uri: &str,
  code_verifier: &str,
) -> Vec<(String, String)> {
  build_token_exchange_form(client_id, code, redirect_uri, code_verifier)
    .into_iter()
    .map(|(k, v)| (k.to_owned(), v))
    .collect()
}

/// Builds key-value form pairs for refresh-token renewal.
#[must_use]
pub fn build_refresh_form_bridge(client_id: &str, refresh_token: &str) -> Vec<(String, String)> {
  build_refresh_form(client_id, refresh_token)
    .into_iter()
    .map(|(k, v)| (k.to_owned(), v))
    .collect()
}

/// Builds key-value form pairs for token revocation.
#[must_use]
pub fn build_revoke_form_bridge(client_id: &str, access_token: &str) -> Vec<(String, String)> {
  build_revoke_form(client_id, access_token)
    .into_iter()
    .map(|(k, v)| (k.to_owned(), v))
    .collect()
}

/// Validates a Discord OAuth redirect URL against `expected_state`.
///
/// # Errors
///
/// Returns [`BridgeError::OAuthCallback`] on state mismatch, denial, or missing code.
pub fn validate_oauth_callback_bridge(
  redirect_url: &str,
  expected_state: &str,
) -> Result<String, BridgeError> {
  validate_oauth_callback(redirect_url, expected_state).map_err(BridgeError::from)
}

/// Validates a Discord OAuth redirect URL against `expected_redirect` and `expected_state`.
///
/// # Errors
///
/// Returns [`BridgeError::OAuthCallback`] on URL/redirect mismatch, state mismatch, denial, or
/// missing code.
pub fn validate_oauth_callback_with_redirect_bridge(
  redirect_url: &str,
  expected_redirect: &str,
  expected_state: &str,
) -> Result<String, BridgeError> {
  validate_oauth_callback_with_redirect(redirect_url, expected_redirect, expected_state)
    .map_err(BridgeError::from)
}

/// Thread-safe pure-safe wrapper around [`AuthSessionReducer`].
#[derive(Debug)]
pub struct AuthSessionBridge {
  inner: Mutex<AuthSessionReducer>,
}

impl AuthSessionBridge {
  /// Creates an empty signed-out session reducer with `margin_secs` renewal margin.
  #[must_use]
  pub const fn new(margin_secs: u64) -> Self {
    Self {
      inner: Mutex::new(AuthSessionReducer::new(margin_secs)),
    }
  }

  fn lock(&self) -> std::sync::MutexGuard<'_, AuthSessionReducer> {
    self.inner.lock().unwrap_or_else(PoisonError::into_inner)
  }

  /// Returns `true` when tokens are currently held.
  #[must_use]
  pub fn is_signed_in(&self) -> bool {
    self.lock().is_signed_in()
  }

  /// Returns the current session epoch.
  #[must_use]
  pub fn epoch(&self) -> u64 {
    self.lock().epoch()
  }

  /// Returns the current tokens, if signed in.
  #[must_use]
  pub fn tokens(&self) -> Option<OAuthTokens> {
    self.lock().tokens().cloned()
  }

  /// Installs fresh tokens on login or restore.
  pub fn sign_in(&self, tokens: OAuthTokens) {
    self.lock().sign_in(tokens);
  }

  /// Clears stored tokens and returns the previous access token (if any).
  #[must_use]
  pub fn sign_out(&self) -> Option<String> {
    self.lock().sign_out()
  }

  /// Checks token validity or starts/coalesces a refresh.
  #[must_use]
  pub fn ensure_valid_token(&self, now_secs: u64) -> EnsureTokenOutcome {
    self.lock().ensure_valid_token(now_secs)
  }

  /// Forces an immediate refresh after `401 oauth_expired`.
  #[must_use]
  pub fn force_refresh(&self) -> EnsureTokenOutcome {
    self.lock().force_refresh()
  }

  /// Completes an in-flight refresh for `epoch`, returning `Some(tokens)` when applied or `None`
  /// when discarded due to sign-out or epoch rotation.
  #[must_use]
  pub fn complete_refresh(&self, epoch: u64, new_tokens: OAuthTokens) -> Option<OAuthTokens> {
    let completion = self.lock().complete_refresh(epoch, new_tokens);
    match completion {
      RefreshCompletion::Applied(tokens) => Some(tokens),
      RefreshCompletion::DiscardedSignedOut => None,
    }
  }

  /// Handles a failed in-flight refresh, returning `true` when it signed the user out.
  #[must_use]
  pub fn fail_refresh(&self, epoch: u64, rejected: bool) -> bool {
    self.lock().fail_refresh(epoch, rejected)
  }

  /// Grants at most one retry per issued token on `401 oauth_expired`.
  #[must_use]
  pub fn should_retry_oauth_expired(&self) -> bool {
    self.lock().should_retry_oauth_expired()
  }
}

/// Builds the serialized JSON GraphQL body for one 7TV discovery page.
///
/// # Errors
///
/// Returns [`BridgeError::Malformed`] if JSON serialization fails.
pub fn build_discovery_request_json(
  mode: DiscoveryMode,
  page: u32,
  filter: &EmoteFilter,
) -> Result<String, BridgeError> {
  let payload = build_discovery_request(mode, page, filter);
  encode_wire(&payload, "7tv-discovery-request")
}

/// Parses a 7TV v4 GraphQL discovery response under `origin`.
///
/// # Errors
///
/// Returns [`BridgeError::Malformed`] if the response is malformed or reports GraphQL errors.
pub fn parse_seventv_page_bridge(
  raw: &str,
  origin: CdnOrigin,
) -> Result<DiscoveryPage, BridgeError> {
  parse_seventv_page(raw, origin).map_err(|msg| BridgeError::Malformed {
    detail: msg.to_owned(),
  })
}

/// Normalizes up to 32 distinct trimmed emote tags from a JSON array string.
///
/// # Errors
///
/// Returns [`BridgeError::Malformed`] if `raw_json` is not valid JSON.
pub fn parse_emote_tags_bridge(raw_json: &str) -> Result<Vec<String>, BridgeError> {
  let value: Value = serde_json::from_str(raw_json).map_err(|_err| BridgeError::Malformed {
    detail: "Invalid tags JSON.".to_owned(),
  })?;
  Ok(read_discovery_tags(Some(&value)))
}

/// Validates a demo or server catalog JSON array.
///
/// # Errors
///
/// Returns [`BridgeError::Malformed`] if the payload is not an array or any entry is invalid.
pub fn parse_catalog_snapshot_bridge(
  raw: &str,
  mode: CatalogParseMode,
) -> Result<Vec<CatalogEmote>, BridgeError> {
  parse_catalog_snapshot(raw, mode).map_err(|msg| BridgeError::Malformed {
    detail: msg.to_owned(),
  })
}

/// Validates a full `/app/v1/catalog` payload, distinguishing a server message from malformed
/// catalog entries.
///
/// # Errors
///
/// Returns [`BridgeError::Malformed`] when `emotes` is present as an array but contains an invalid
/// entry.
pub fn parse_server_catalog_bridge(raw: &str) -> Result<ServerCatalogOutcome, BridgeError> {
  let Ok(root) = serde_json::from_str::<Value>(raw) else {
    return Ok(ServerCatalogOutcome::Message(
      "Could not load server emotes.".to_owned(),
    ));
  };
  let Some(obj) = root.as_object() else {
    return Ok(ServerCatalogOutcome::Message(
      "Could not load server emotes.".to_owned(),
    ));
  };
  if !obj.get("emotes").is_some_and(Value::is_array) {
    let message = obj
      .get("message")
      .and_then(Value::as_str)
      .unwrap_or("Could not load server emotes.")
      .to_owned();
    return Ok(ServerCatalogOutcome::Message(message));
  }
  parse_server_catalog(raw)
    .map(ServerCatalogOutcome::Catalog)
    .map_err(|detail| BridgeError::Malformed { detail })
}

/// Filters `emotes` according to `filter`.
#[must_use]
pub fn filter_catalog_emotes_bridge(
  emotes: Vec<CatalogEmote>,
  filter: &EmoteFilter,
) -> Vec<CatalogEmote> {
  emotes
    .into_iter()
    .filter(|emote| filter.matches(emote))
    .collect()
}

/// Tests whether a single `emote` matches `filter`.
#[must_use]
pub fn filter_matches_emote_bridge(filter: &EmoteFilter, emote: &CatalogEmote) -> bool {
  filter.matches(emote)
}

/// Computes synthetic display tags (`source`, `Animated`/`Static`, `Overlaying`/`Regular`, `Added`)
/// for `emote`.
#[must_use]
pub fn synthetic_tags_bridge(emote: &CatalogEmote) -> Vec<String> {
  synthetic_tags(emote)
    .into_iter()
    .map(str::to_owned)
    .collect()
}

/// Applies the server catalog's `added` state and `compose_token` to discovery emotes.
#[must_use]
pub fn resolve_discovery_against_catalog_bridge(
  discovery: &[DiscoveryEmote],
  catalog: &[CatalogEmote],
  can_compose_discovery: bool,
) -> Vec<CatalogEmote> {
  resolve_discovery_against_catalog(discovery, catalog, can_compose_discovery)
}

/// Thread-safe wrapper around [`DiscoveryCache`].
#[derive(Debug)]
pub struct DiscoveryCacheBridge {
  inner: Mutex<DiscoveryCache>,
}

impl DiscoveryCacheBridge {
  /// Creates an empty discovery cache with `ttl_secs` and `max_entries` cap.
  #[must_use]
  pub const fn new(ttl_secs: u64, max_entries: usize) -> Self {
    Self {
      inner: Mutex::new(DiscoveryCache::new(ttl_secs, max_entries)),
    }
  }

  fn lock(&self) -> std::sync::MutexGuard<'_, DiscoveryCache> {
    self.inner.lock().unwrap_or_else(PoisonError::into_inner)
  }

  /// Advances and returns a new monotonic request ticket.
  #[must_use]
  pub fn begin_request(&self) -> u64 {
    self.lock().begin_request()
  }

  /// Returns the current monotonic request ticket.
  #[must_use]
  pub fn ticket(&self) -> u64 {
    self.lock().ticket()
  }

  /// Returns the active discovery emotes currently displayed.
  #[must_use]
  pub fn active_emotes(&self) -> Vec<DiscoveryEmote> {
    self.lock().active_emotes().to_vec()
  }

  /// Returns the active 1-based page number (`0` before any load).
  #[must_use]
  pub fn active_page(&self) -> u32 {
    self.lock().active_page()
  }

  /// Returns whether another page is available after `active_page`.
  #[must_use]
  pub fn has_more(&self) -> bool {
    self.lock().has_more()
  }

  /// Clears all cached discovery entries.
  pub fn clear(&self) {
    self.lock().clear();
  }

  /// Looks up a fresh cached entry for `(mode, filter)` at `now_secs`.
  #[must_use]
  pub fn try_apply_cached(
    &self,
    mode: DiscoveryMode,
    filter: &EmoteFilter,
    now_secs: u64,
  ) -> Option<Vec<DiscoveryEmote>> {
    let key = DiscoveryCacheKey::from_filter(mode, filter);
    self
      .lock()
      .try_apply_cached(&key, now_secs)
      .map(<[DiscoveryEmote]>::to_vec)
  }

  /// Applies a fetched `page` when `ticket` matches, updating cache and returning merged emotes.
  #[expect(
    clippy::too_many_arguments,
    reason = "Cache apply_page takes ticket, query key parts, page number, page payload, and timestamp"
  )]
  #[must_use]
  pub fn apply_page(
    &self,
    ticket: u64,
    mode: DiscoveryMode,
    filter: &EmoteFilter,
    page_num: u32,
    page: &DiscoveryPage,
    now_secs: u64,
  ) -> Option<Vec<DiscoveryEmote>> {
    let key = DiscoveryCacheKey::from_filter(mode, filter);
    self
      .lock()
      .apply_page(ticket, key, page_num, page, now_secs)
      .map(<[DiscoveryEmote]>::to_vec)
  }
}

/// Computes the bounded watch reconnect delay in seconds (`min(2^attempt, 30)`).
#[must_use]
pub const fn catalog_watch_delay_secs(attempt: u32) -> u64 {
  watch_delay_secs(attempt)
}

/// Computes the bounded watch reconnect delay in milliseconds (`1000..=30000`).
#[must_use]
pub const fn catalog_watch_delay_ms(attempt: u32) -> u64 {
  watch_delay_ms(attempt)
}

/// Converts an `http(s)` Botge base URL into the `/app/v1/catalog/ws` WebSocket URL.
///
/// # Errors
///
/// Returns [`BridgeError::Validation`] if `api_base_url` is invalid or uses a non-HTTP scheme.
pub fn catalog_watch_ws_url(api_base_url: &str) -> Result<String, BridgeError> {
  watch_ws_url(api_base_url).map_err(|msg| BridgeError::Validation {
    detail: msg.to_owned(),
  })
}

/// Converts an `http(s)` Botge base URL into the `/app/v1/{suffix}` WebSocket URL.
///
/// # Errors
///
/// Returns [`BridgeError::Validation`] if `api_base_url` is invalid or uses a non-HTTP scheme.
pub fn catalog_socket_ws_url(api_base_url: &str, suffix: &str) -> Result<String, BridgeError> {
  socket_ws_url(api_base_url, suffix).map_err(|msg| BridgeError::Validation {
    detail: msg.to_owned(),
  })
}

/// Thread-safe wrapper around [`WatchReducer`].
#[derive(Debug, Default)]
pub struct WatchReducerBridge {
  inner: Mutex<WatchReducer>,
}

impl WatchReducerBridge {
  /// Creates an idle watch reducer.
  #[must_use]
  pub const fn new() -> Self {
    Self {
      inner: Mutex::new(WatchReducer::new()),
    }
  }

  fn lock(&self) -> std::sync::MutexGuard<'_, WatchReducer> {
    self.inner.lock().unwrap_or_else(PoisonError::into_inner)
  }

  /// Returns the current [`WatchStatus`].
  #[must_use]
  pub fn status(&self) -> WatchStatus {
    self.lock().status()
  }

  /// Returns the current reconnect attempt counter.
  #[must_use]
  pub fn reconnect_attempt(&self) -> u32 {
    self.lock().reconnect_attempt()
  }

  /// Returns whether at least one `watching` confirmation has been seen.
  #[must_use]
  pub fn connected_before(&self) -> bool {
    self.lock().connected_before()
  }

  /// Advances the watch state machine for `input`.
  #[must_use]
  pub fn step(&self, input: WatchEventInput) -> WatchTransition {
    self.lock().step(input)
  }
}

/// Thread-safe wrapper around [`CatalogSyncState`].
#[derive(Debug, Default)]
pub struct CatalogSyncBridge {
  inner: Mutex<CatalogSyncState>,
}

impl CatalogSyncBridge {
  /// Creates an empty catalog synchronization state.
  #[must_use]
  pub const fn new() -> Self {
    Self {
      inner: Mutex::new(CatalogSyncState::new()),
    }
  }

  fn lock(&self) -> std::sync::MutexGuard<'_, CatalogSyncState> {
    self.inner.lock().unwrap_or_else(PoisonError::into_inner)
  }

  /// Returns the active guild ID, if any.
  #[must_use]
  pub fn guild_id(&self) -> Option<String> {
    self.lock().guild_id().map(str::to_owned)
  }

  /// Returns the active catalog epoch.
  #[must_use]
  pub fn catalog_epoch(&self) -> u64 {
    self.lock().catalog_epoch()
  }

  /// Returns the latest applied catalog epoch, if any.
  #[must_use]
  pub fn loaded_epoch(&self) -> Option<u64> {
    self.lock().loaded_epoch()
  }

  /// Returns the currently loaded catalog page, if any.
  #[must_use]
  pub fn catalog(&self) -> Option<CatalogPage> {
    self.lock().catalog().cloned()
  }

  /// Returns whether a catalog refresh is currently pending.
  #[must_use]
  pub fn needs_refresh(&self) -> bool {
    self.lock().needs_refresh()
  }

  /// Returns the selected 7TV emote IDs.
  #[must_use]
  pub fn selected_ids(&self) -> Vec<String> {
    self.lock().selected_ids().to_vec()
  }

  /// Returns whether settings have unsaved edits.
  #[must_use]
  pub fn dirty_settings(&self) -> bool {
    self.lock().dirty_settings()
  }

  /// Returns the pending guild navigation blocked behind `dirty_settings`, if any.
  #[must_use]
  pub fn pending_nav(&self) -> Option<String> {
    self.lock().pending_nav().map(str::to_owned)
  }

  /// Returns the embedded watch status.
  #[must_use]
  pub fn watch_status(&self) -> WatchStatus {
    self.lock().watch().status()
  }

  /// Returns the embedded watch reconnect attempt counter.
  #[must_use]
  pub fn watch_reconnect_attempt(&self) -> u32 {
    self.lock().watch().reconnect_attempt()
  }

  /// Returns whether the embedded watch reducer has previously connected.
  #[must_use]
  pub fn watch_connected_before(&self) -> bool {
    self.lock().watch().connected_before()
  }

  /// Feeds a watch event into the embedded watch reducer.
  #[must_use]
  pub fn step_watch(&self, input: WatchEventInput) -> WatchTransition {
    self.lock().step_watch(input)
  }

  /// Requests switching to `guild_id`, returning `false` if blocked by dirty settings.
  #[must_use]
  pub fn select_guild(&self, guild_id: String) -> bool {
    self.lock().select_guild(guild_id)
  }

  /// Requests navigating to `target_guild` (deferring if `dirty_settings` is `true`).
  #[must_use]
  pub fn request_navigation(&self, target_guild: String) -> bool {
    self.lock().request_navigation(target_guild)
  }

  /// Marks settings as dirty.
  pub fn edit_settings(&self) {
    self.lock().edit_settings();
  }

  /// Clears dirty settings and optionally switches to the deferred guild.
  #[must_use]
  pub fn save_or_discard_settings(&self, proceed_pending: bool) -> Option<String> {
    self.lock().save_or_discard_settings(proceed_pending)
  }

  /// Advances `catalog_epoch` before starting a fresh catalog fetch.
  #[must_use]
  pub fn begin_catalog_load(&self) -> u64 {
    self.lock().begin_catalog_load()
  }

  /// Applies a fetched `CatalogPage` if `epoch` matches.
  #[must_use]
  pub fn apply_catalog_page(&self, epoch: u64, page: CatalogPage) -> bool {
    self.lock().apply_catalog_page(epoch, page)
  }

  /// Marks `epoch` as loaded without replacing an external catalog store.
  #[must_use]
  pub fn mark_catalog_loaded(&self, epoch: u64) -> bool {
    self.lock().mark_catalog_loaded(epoch)
  }

  /// Toggles selection of `id` up to the 12-item batch cap.
  #[must_use]
  pub fn toggle_select(&self, id: &str) -> bool {
    self.lock().toggle_select(id)
  }

  /// Applies batch emote changes, retaining only failed IDs in `selected_ids`.
  #[must_use]
  pub fn apply_batch_result(&self, results: &[EmoteChange]) -> BatchSummary {
    self.lock().apply_batch_result(results)
  }
}

/// Truncates `typed` to `hint`'s Unicode scalar count during `round`.
#[must_use]
pub fn limited_guess_bridge(phase: Option<GamePhase>, hint: Option<&str>, typed: &str) -> String {
  limited_guess(phase, hint, typed)
}

/// Formats `hint` with spaces between Unicode scalars.
#[must_use]
pub fn format_hint_slots_bridge(hint: Option<&str>) -> String {
  format_hint_slots(hint)
}

/// Returns `true` when `snapshot` is in an active match phase.
#[must_use]
pub const fn snapshot_is_playing(snapshot: &GameSnapshot) -> bool {
  snapshot.is_playing()
}

/// Evaluates the final match outcome for `snapshot`.
#[must_use]
pub fn snapshot_match_result(snapshot: &GameSnapshot) -> Option<MatchResult> {
  snapshot.match_result()
}

/// Returns the 1-based rank of `player_id` in `snapshot`, or `None` if absent.
#[must_use]
pub fn snapshot_rank_of(snapshot: &GameSnapshot, player_id: &str) -> Option<u32> {
  snapshot
    .rank_of(player_id)
    .and_then(|rank| u32::try_from(rank).ok())
}

/// Computes the Guess image blur radius for `remaining_secs` out of `round_secs`.
#[must_use]
pub fn guess_blur_radius(remaining_secs: f64, round_secs: f64) -> f64 {
  GameSnapshot::blur_radius(remaining_secs, round_secs)
}

/// Computes the automatic reconnect delay in milliseconds for `step` given `max_auto_reconnect`.
#[must_use]
pub fn guess_reconnect_delay_ms(step: u32, max_auto_reconnect: u32) -> Option<u64> {
  let step_usize = usize::try_from(step).unwrap_or(usize::MAX);
  let max_usize = usize::try_from(max_auto_reconnect).unwrap_or(usize::MAX);
  reconnect_delay_ms(step_usize, max_usize)
}

/// Thread-safe wrapper around [`GuessState`].
#[derive(Debug, Default)]
pub struct GuessStateBridge {
  inner: Mutex<GuessState>,
}

impl GuessStateBridge {
  /// Creates an idle Guess state machine with up to `max_auto_reconnect` retries.
  #[must_use]
  pub fn new(max_auto_reconnect: u32) -> Self {
    let cap = usize::try_from(max_auto_reconnect).unwrap_or(usize::MAX);
    Self {
      inner: Mutex::new(GuessState::new(cap)),
    }
  }

  fn lock(&self) -> std::sync::MutexGuard<'_, GuessState> {
    self.inner.lock().unwrap_or_else(PoisonError::into_inner)
  }

  /// Returns the current connection generation.
  #[must_use]
  pub fn generation(&self) -> u64 {
    self.lock().generation()
  }

  /// Returns `true` when connected and joined.
  #[must_use]
  pub fn connected(&self) -> bool {
    self.lock().connected()
  }

  /// Returns the active or connecting room identifier, if any.
  #[must_use]
  pub fn room(&self) -> Option<String> {
    self.lock().room().map(str::to_owned)
  }

  /// Returns the latest room snapshot, if any.
  #[must_use]
  pub fn snapshot(&self) -> Option<GameSnapshot> {
    self.lock().snapshot().cloned()
  }

  /// Returns the signed-in user ID for the active room, if known.
  #[must_use]
  pub fn user_id(&self) -> Option<String> {
    self.lock().user_id().map(str::to_owned)
  }

  /// Returns the current draft guess text.
  #[must_use]
  pub fn draft(&self) -> String {
    self.lock().draft().to_owned()
  }

  /// Returns `true` if the last guess in the active round was rejected.
  #[must_use]
  pub fn was_wrong(&self) -> bool {
    self.lock().was_wrong()
  }

  /// Returns the latest terminal notice, if any.
  #[must_use]
  pub fn notice(&self) -> Option<String> {
    self.lock().notice().map(str::to_owned)
  }

  /// Returns the current automatic reconnect attempt count.
  #[must_use]
  pub fn reconnect_attempt(&self) -> u32 {
    u32::try_from(self.lock().reconnect_attempt()).unwrap_or(u32::MAX)
  }

  /// Returns the configured maximum number of automatic reconnects.
  #[must_use]
  pub fn max_auto_reconnect(&self) -> u32 {
    u32::try_from(self.lock().max_auto_reconnect()).unwrap_or(u32::MAX)
  }

  /// Returns `true` when a match is currently running.
  #[must_use]
  pub fn is_playing(&self) -> bool {
    self.lock().is_playing()
  }

  /// Returns `true` when leaving now would abandon an active connected match.
  #[must_use]
  pub fn needs_leave_confirmation(&self) -> bool {
    self.lock().needs_leave_confirmation()
  }

  /// Starts joining `room` and returns emitted [`GuessEffect`] items.
  #[must_use]
  pub fn begin_join(&self, room: String) -> Vec<GuessEffect> {
    self.lock().begin_join(room)
  }

  /// Handles an initial join failure before the socket ever joined.
  #[must_use]
  pub fn join_failed(&self, msg: String) -> Option<u64> {
    self.lock().join_failed(msg)
  }

  /// Marks the room connection as open and joined.
  pub fn joined(&self, room: String, user_id: Option<String>) {
    self.lock().joined(room, user_id);
  }

  /// Applies an incoming [`GameMessage`] for `generation`.
  #[must_use]
  pub fn on_message(&self, generation: u64, msg: GameMessage) -> Vec<GuessEffect> {
    self.lock().on_message(generation, msg)
  }

  /// Updates the draft guess, truncating to the active round's hint length.
  pub fn set_draft(&self, text: &str) {
    self.lock().set_draft(text);
  }

  /// Validates and consumes the current draft for submission.
  #[must_use]
  pub fn prepare_submit(&self) -> Option<String> {
    self.lock().prepare_submit()
  }

  /// Handles an unexpected socket disconnect for `generation`.
  #[must_use]
  pub fn on_disconnect(&self, generation: u64, reason: String) -> Option<u64> {
    self.lock().on_disconnect(generation, reason)
  }

  /// Returns `true` when an automatic reconnect timer firing should trigger a rejoin.
  #[must_use]
  pub fn retry_timer(&self) -> bool {
    self.lock().retry_timer()
  }

  /// Leaves the room and returns emitted [`GuessEffect`] items.
  #[must_use]
  pub fn leave(&self) -> Vec<GuessEffect> {
    self.lock().leave()
  }
}
