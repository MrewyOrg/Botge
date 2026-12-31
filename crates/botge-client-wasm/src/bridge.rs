//! Pure-safe JSON bridge between `botge_client_core` and the WebAssembly ABI surface.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use botge_client_core::{
  catalog_sync::{CatalogSyncState, WatchEventInput, WatchReducer, watch_delay_ms, watch_ws_url},
  discovery::{
    CatalogParseMode, CdnOrigin, DiscoveryCache, DiscoveryCacheKey, DiscoveryEmote, DiscoveryMode,
    DiscoveryPage, EmoteFilter, build_discovery_request, parse_catalog_snapshot,
    parse_server_catalog, parse_seventv_page, read_discovery_tags,
    resolve_discovery_against_catalog, synthetic_tags,
  },
  guess::{GuessState, MatchResult, format_hint_slots, limited_guess},
  oauth::{
    AuthSessionReducer, OAuthCallbackError, OAuthTokens, RefreshCompletion, TokenError,
    base64url_no_pad, build_authorize_url, build_refresh_form, build_revoke_form,
    build_token_exchange_form, constant_time_eq, parse_activity_access_token,
    parse_discord_token_response, validate_oauth_callback,
  },
  validation::{
    CdnUrlPolicy, GameRoomCode, ROOM_CODE_LENGTH, ServerUrlPolicy, border_css_hex,
    is_compose_token, is_valid_bearer_token, is_valid_game_image_token, is_valid_seventv_id,
    normalize_api_base_url, normalize_border_hex, parse_seventv_emote_url, resolve_cdn_image_url,
    validate_snowflake,
  },
  wire::{
    AddEmoteResponse, ApiErrorKind, BorderResponse, CatalogEmote, CatalogHistoryResponse,
    CatalogPage, CatalogPreview, EmoteChange, EmoteSettingsResponse, GameMessage, GamePhase,
    GameSnapshot, GameTicket, GuildsResponse, RemoveEmoteResponse, RestoredCatalogResponse,
    VoiceSettingsResponse, WatchEvent, WatchTicket, map_http_error,
  },
};
use serde::{Deserialize, Serialize};
use serde_json::Value;

/// Serializes any `Serialize` value to JSON without panicking.
fn to_json<T: Serialize>(value: &T) -> String {
  serde_json::to_string(value)
    .unwrap_or_else(|_err| String::from("{\"ok\":false,\"message\":\"Serialization failed.\"}"))
}

/// Serializes a successful JSON outcome `{ "ok": true, "data": ... }`.
fn ok_json<T: Serialize>(data: &T) -> String {
  serde_json::to_string(&serde_json::json!({ "ok": true, "data": data }))
    .unwrap_or_else(|_err| String::from("{\"ok\":false,\"message\":\"Serialization failed.\"}"))
}

/// Serializes a failed JSON outcome `{ "ok": false, "message": ..., "kind": ... }`.
fn err_json(message: &str, kind: Option<&'static str>) -> String {
  serde_json::to_string(&serde_json::json!({
    "ok": false,
    "message": message,
    "kind": kind,
  }))
  .unwrap_or_else(|_err| String::from("{\"ok\":false,\"message\":\"Serialization failed.\"}"))
}

/// Serializes a `Result<T, String>` into a JSON outcome string.
fn result_to_json<T: Serialize>(res: Result<T, String>) -> String {
  match res {
    Ok(val) => ok_json(&val),
    Err(msg) => err_json(&msg, None),
  }
}

/// Maps [`ApiErrorKind`] to its canonical snake-case string.
const fn api_error_kind_str(kind: ApiErrorKind) -> &'static str {
  match kind {
    ApiErrorKind::OAuthExpired => "oauth_expired",
    ApiErrorKind::InvalidInput => "invalid_input",
    ApiErrorKind::Forbidden => "forbidden",
    ApiErrorKind::NotFound => "not_found",
    ApiErrorKind::Conflict => "conflict",
    ApiErrorKind::RateLimited => "rate_limited",
    ApiErrorKind::Unavailable => "unavailable",
    ApiErrorKind::Network => "network",
    ApiErrorKind::Malformed => "malformed",
  }
}

/// Normalized Guess room code DTO.
#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct RoomCodeDto {
  code: String,
  instance_id: String,
}

/// Parsed batch emote change summary DTO.
#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct ParsedEmoteChangesDto {
  succeeded: Vec<String>,
  failure: String,
}

/// Server catalog outcome DTO distinguishing a catalog page from a server status message.
#[derive(Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum ServerCatalogOutcomeDto {
  Catalog { page: CatalogPage },
  Message { message: String },
}

/// Evaluated Guess snapshot DTO.
#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct SnapshotEvaluationDto {
  is_playing: bool,
  match_result: Option<MatchResult>,
  rank: Option<usize>,
  blur: f64,
}

/// Parses a `ServerUrlPolicy` name (`"strict"` or `"extension"` / `"extension_user_input"`).
///
/// # Errors
///
/// Returns an error string when `policy` is not recognized.
fn parse_server_url_policy(policy: &str) -> Result<ServerUrlPolicy, String> {
  match policy {
    "strict" => Ok(ServerUrlPolicy::Strict),
    "extension" | "extension_user_input" => Ok(ServerUrlPolicy::ExtensionUserInput),
    _ => Err(format!("Unsupported server URL policy: {policy}.")),
  }
}

/// Parses a `CdnUrlPolicy` name (`"preserve_extension"` or `"force_gif_or_png"`).
///
/// # Errors
///
/// Returns an error string when `policy` is not recognized.
fn parse_cdn_url_policy(policy: &str) -> Result<CdnUrlPolicy, String> {
  match policy {
    "preserve_extension" => Ok(CdnUrlPolicy::PreserveExtension),
    "force_gif_or_png" => Ok(CdnUrlPolicy::ForceGifOrPng),
    _ => Err(format!("Unsupported CDN URL policy: {policy}.")),
  }
}

/// Parses a `DiscoveryMode` name (`"trending"` or `"top"`).
///
/// # Errors
///
/// Returns an error string when `mode` is not recognized.
fn parse_discovery_mode(mode: &str) -> Result<DiscoveryMode, String> {
  match mode {
    "trending" => Ok(DiscoveryMode::Trending),
    "top" => Ok(DiscoveryMode::Top),
    _ => Err(format!("Unsupported discovery mode: {mode}.")),
  }
}

/// Parses a `CdnOrigin` name (`"relative_proxy"` or `"absolute_cdn"`).
///
/// # Errors
///
/// Returns an error string when `origin` is not recognized.
fn parse_cdn_origin(origin: &str) -> Result<CdnOrigin, String> {
  match origin {
    "relative_proxy" => Ok(CdnOrigin::RelativeProxy),
    "absolute_cdn" => Ok(CdnOrigin::AbsoluteCdn),
    _ => Err(format!("Unsupported CDN origin: {origin}.")),
  }
}

/// Parses a `CatalogParseMode` name (`"demo"` or `"server"`).
///
/// # Errors
///
/// Returns an error string when `mode` is not recognized.
fn parse_catalog_mode(mode: &str) -> Result<CatalogParseMode, String> {
  match mode {
    "demo" => Ok(CatalogParseMode::Demo),
    "server" => Ok(CatalogParseMode::Server),
    _ => Err(format!("Unsupported catalog parse mode: {mode}.")),
  }
}

/// Parses a `GamePhase` name.
///
/// # Errors
///
/// Returns an error string when `phase` is not a recognized `GamePhase`.
fn parse_game_phase(phase: &str) -> Result<GamePhase, String> {
  serde_json::from_value::<GamePhase>(Value::String(phase.to_owned()))
    .map_err(|_err| format!("Unsupported game phase: {phase}."))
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

/// Validates a Discord numeric snowflake string and returns a JSON outcome.
#[must_use]
pub fn validate_snowflake_json(raw: &str, label: &str) -> String {
  result_to_json(validate_snowflake(raw, label).map_err(|err| err.message))
}

/// Returns `true` when `raw` is a valid 17..=20-digit Discord snowflake ID.
#[must_use]
pub fn valid_discord_id(raw: &str) -> bool {
  validate_snowflake(raw, "Discord ID").is_ok()
}

/// Validates a bearer token against Botge's accepted character and length rules.
#[must_use]
pub fn valid_bearer_token(raw: &str) -> bool {
  is_valid_bearer_token(raw)
}

/// Normalizes a Botge server base URL under `policy` and returns a JSON outcome.
#[must_use]
pub fn normalize_api_base_url_json(raw: &str, policy: &str) -> String {
  let res = parse_server_url_policy(policy)
    .and_then(|parsed| normalize_api_base_url(raw, parsed).map_err(|err| err.message));
  result_to_json(res)
}

/// Normalizes a hex border color input and returns a JSON outcome.
#[must_use]
pub fn normalize_border_hex_json(raw: &str) -> String {
  result_to_json(normalize_border_hex(raw).map_err(|err| err.message))
}

/// Converts a border hex color into CSS `#rrggbb`, or `None` when empty or invalid.
#[must_use]
pub fn border_css_hex_opt(server_hex: &str) -> Option<String> {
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

/// Resolves a `/7tv-cdn/...` path under `policy` and returns a JSON outcome of `Option<String>`.
#[must_use]
pub fn resolve_cdn_image_url_json(path: &str, policy: &str, animated: bool) -> String {
  let res =
    parse_cdn_url_policy(policy).map(|parsed| resolve_cdn_image_url(path, parsed, animated));
  result_to_json(res)
}

/// Parses a Guess room code and returns JSON `{ code, instanceId }`, or `None` if invalid.
#[must_use]
pub fn parse_game_room_code_json(raw: &str) -> Option<String> {
  GameRoomCode::parse(raw).map(|room| {
    to_json(&RoomCodeDto {
      code: room.code().to_owned(),
      instance_id: room.instance_id(),
    })
  })
}

/// Derives a 6-character Guess room code from 6 random bytes and returns a JSON outcome.
#[must_use]
pub fn room_code_from_random_bytes_json(bytes: &[u8]) -> String {
  let Ok(fixed) = <[u8; ROOM_CODE_LENGTH]>::try_from(bytes) else {
    return err_json("Expected exactly 6 random bytes.", Some("invalid_input"));
  };
  let room = GameRoomCode::from_random_bytes(fixed);
  ok_json(&RoomCodeDto {
    code: room.code().to_owned(),
    instance_id: room.instance_id(),
  })
}

/// Maps an HTTP error status and body to serialized `ApiError` JSON.
#[must_use]
pub fn map_http_error_json(status: u16, body: &str) -> String {
  to_json(&map_http_error(status, body.as_bytes()))
}

/// Parses a JSON payload using serde and returns a JSON outcome.
fn decode_wire<T: for<'de> Deserialize<'de> + Serialize>(raw: &str, label: &str) -> String {
  let parsed =
    serde_json::from_str::<T>(raw).map_err(|_err| format!("Malformed Botge {label} response."));
  match parsed {
    Ok(val) => ok_json(&val),
    Err(msg) => err_json(&msg, Some("malformed")),
  }
}

/// Validates and decodes a `POST /app/v1/guilds` JSON response.
#[must_use]
pub fn parse_guilds_response_json(raw: &str) -> String {
  decode_wire::<GuildsResponse>(raw, "guilds")
}

/// Validates and decodes a `POST /app/v1/catalog` JSON response.
#[must_use]
pub fn parse_catalog_page_json(raw: &str) -> String {
  decode_wire::<CatalogPage>(raw, "catalog")
}

/// Validates and decodes a `POST /app/v1/emotes` JSON response.
#[must_use]
pub fn parse_add_emote_response_json(raw: &str) -> String {
  decode_wire::<AddEmoteResponse>(raw, "add-emote")
}

/// Validates and decodes a `POST /app/v1/emotes/remove` JSON response.
#[must_use]
pub fn parse_remove_emote_response_json(raw: &str) -> String {
  decode_wire::<RemoveEmoteResponse>(raw, "remove-emote")
}

/// Validates a `POST /app/v1/emotes/batch` array against `requested_ids_json`.
#[must_use]
pub fn parse_emote_changes_json(raw: &str, requested_ids_json: &str) -> String {
  let Ok(ids) = serde_json::from_str::<Vec<String>>(requested_ids_json) else {
    return err_json("Invalid requested emote ID list.", Some("invalid_input"));
  };
  let Ok(items) = serde_json::from_str::<Vec<Value>>(raw) else {
    return err_json("Invalid bulk emote response.", Some("malformed"));
  };
  let id_set: BTreeSet<&str> = ids.iter().map(String::as_str).collect();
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
  ok_json(&ParsedEmoteChangesDto { succeeded, failure })
}

/// Strictly decodes a `POST /app/v1/emotes/batch` JSON array into `Vec<EmoteChange>`.
#[must_use]
pub fn parse_emote_changes_strict_json(raw: &str) -> String {
  decode_wire::<Vec<EmoteChange>>(raw, "emote-changes")
}

/// Validates and decodes a `VoiceSettingsResponse` JSON payload.
#[must_use]
pub fn parse_voice_settings_response_json(raw: &str) -> String {
  decode_wire::<VoiceSettingsResponse>(raw, "voice-settings")
}

/// Validates and decodes an `EmoteSettingsResponse` JSON payload.
#[must_use]
pub fn parse_emote_settings_response_json(raw: &str) -> String {
  decode_wire::<EmoteSettingsResponse>(raw, "emote-settings")
}

/// Validates and decodes a `BorderResponse` JSON payload.
#[must_use]
pub fn parse_border_response_json(raw: &str) -> String {
  decode_wire::<BorderResponse>(raw, "border")
}

/// Validates and decodes a `CatalogHistoryResponse` JSON payload.
#[must_use]
pub fn parse_catalog_history_response_json(raw: &str) -> String {
  decode_wire::<CatalogHistoryResponse>(raw, "catalog-history")
}

/// Validates and decodes a `CatalogPreview` JSON payload.
#[must_use]
pub fn parse_catalog_preview_json(raw: &str) -> String {
  decode_wire::<CatalogPreview>(raw, "catalog-preview")
}

/// Validates and decodes a `RestoredCatalogResponse` JSON payload.
#[must_use]
pub fn parse_restored_catalog_response_json(raw: &str) -> String {
  decode_wire::<RestoredCatalogResponse>(raw, "catalog-restored")
}

/// Validates and decodes a `WatchTicket` JSON payload.
#[must_use]
pub fn parse_watch_ticket_json(raw: &str) -> String {
  decode_wire::<WatchTicket>(raw, "watch-ticket")
}

/// Validates and decodes a `WatchEvent` JSON frame.
#[must_use]
pub fn parse_watch_event_json(raw: &str) -> String {
  decode_wire::<WatchEvent>(raw, "watch-event")
}

/// Validates and decodes a `GameTicket` JSON payload.
#[must_use]
pub fn parse_game_ticket_json(raw: &str) -> String {
  decode_wire::<GameTicket>(raw, "game-ticket")
}

/// Validates and decodes a `GameMessage` JSON frame.
#[must_use]
pub fn parse_game_message_json(raw: &str) -> String {
  decode_wire::<GameMessage>(raw, "game-message")
}

/// Parses a Discord `/oauth2/token` HTTP response into a JSON outcome.
#[must_use]
pub fn parse_discord_token_response_json(status: u16, body: &str, now_secs: u64) -> String {
  match parse_discord_token_response(status, body, now_secs) {
    Ok(tokens) => ok_json(&tokens),
    Err(err) => {
      let kind = match &err {
        TokenError::Rejected(_) => "rejected",
        TokenError::RateLimited(_) => "rate_limited",
        TokenError::Unavailable(_) => "unavailable",
        TokenError::Malformed(_) => "malformed",
      };
      err_json(&err.to_string(), Some(kind))
    }
  }
}

/// Parses an Activity `/botge-api/auth` HTTP response into a JSON outcome.
#[must_use]
pub fn parse_activity_access_token_json(status: u16, body: &str, now_ms: u64) -> String {
  match parse_activity_access_token(status, body, now_ms) {
    Ok(token) => ok_json(&token),
    Err(err) => err_json(&err.message, Some(api_error_kind_str(err.kind))),
  }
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
  let tokens = OAuthTokens {
    access_token: String::new(),
    refresh_token: None,
    expires_at,
    scope: String::new(),
  };
  tokens.is_expiring(now_secs, margin_secs)
}

/// Builds a Discord `OAuth2` PKCE authorization URL and returns a JSON outcome.
#[must_use]
pub fn build_authorize_url_json(
  authorize_endpoint: &str,
  client_id: &str,
  redirect_uri: &str,
  code_challenge: &str,
  state: &str,
) -> String {
  match build_authorize_url(
    authorize_endpoint,
    client_id,
    redirect_uri,
    code_challenge,
    state,
  ) {
    Ok(url) => ok_json(&url),
    Err(err) => err_json(&err.to_string(), Some("invalid_url")),
  }
}

/// Builds the JSON array of `[key, value]` pairs for authorization-code token exchange.
#[must_use]
pub fn build_token_exchange_form_json(
  client_id: &str,
  code: &str,
  redirect_uri: &str,
  code_verifier: &str,
) -> String {
  to_json(&build_token_exchange_form(
    client_id,
    code,
    redirect_uri,
    code_verifier,
  ))
}

/// Builds the JSON array of `[key, value]` pairs for refresh-token renewal.
#[must_use]
pub fn build_refresh_form_json(client_id: &str, refresh_token: &str) -> String {
  to_json(&build_refresh_form(client_id, refresh_token))
}

/// Builds the JSON array of `[key, value]` pairs for token revocation.
#[must_use]
pub fn build_revoke_form_json(client_id: &str, access_token: &str) -> String {
  to_json(&build_revoke_form(client_id, access_token))
}

/// Validates a Discord OAuth redirect URL against `expected_state` and returns a JSON outcome.
#[must_use]
pub fn validate_oauth_callback_json(redirect_url: &str, expected_state: &str) -> String {
  match validate_oauth_callback(redirect_url, expected_state) {
    Ok(code) => ok_json(&code),
    Err(err) => {
      let kind = match &err {
        OAuthCallbackError::InvalidUrl(_) => "invalid_url",
        OAuthCallbackError::Denied(_) => "denied",
        OAuthCallbackError::StateMismatch => "state_mismatch",
        OAuthCallbackError::MissingCode => "missing_code",
      };
      err_json(&err.to_string(), Some(kind))
    }
  }
}

/// Host-testable wrapper around [`AuthSessionReducer`].
#[derive(Clone, Debug)]
pub struct AuthSessionBridge {
  inner: AuthSessionReducer,
}

impl AuthSessionBridge {
  /// Creates an empty signed-out session reducer with `margin_secs` renewal margin.
  #[must_use]
  pub const fn new(margin_secs: u64) -> Self {
    Self {
      inner: AuthSessionReducer::new(margin_secs),
    }
  }

  /// Returns `true` when tokens are currently held.
  #[must_use]
  pub const fn is_signed_in(&self) -> bool {
    self.inner.is_signed_in()
  }

  /// Returns the current session epoch.
  #[must_use]
  pub const fn epoch(&self) -> u64 {
    self.inner.epoch()
  }

  /// Returns the current tokens serialized as JSON, if signed in.
  #[must_use]
  pub fn tokens_json(&self) -> Option<String> {
    self.inner.tokens().map(to_json)
  }

  /// Installs fresh tokens serialized as JSON and returns a JSON outcome.
  #[must_use]
  pub fn sign_in_json(&mut self, tokens_json: &str) -> String {
    let Ok(tokens) = serde_json::from_str::<OAuthTokens>(tokens_json) else {
      return err_json("Invalid OAuth token JSON.", Some("invalid_input"));
    };
    self.inner.sign_in(tokens);
    ok_json(&true)
  }

  /// Clears stored tokens and returns the previous access token (if any).
  pub fn sign_out(&mut self) -> Option<String> {
    self.inner.sign_out()
  }

  /// Checks token validity or starts/coalesces a refresh, returning `EnsureTokenOutcome` JSON.
  #[must_use]
  pub fn ensure_valid_token_json(&mut self, now_secs: u64) -> String {
    to_json(&self.inner.ensure_valid_token(now_secs))
  }

  /// Forces an immediate refresh after `401 oauth_expired`, returning `EnsureTokenOutcome` JSON.
  #[must_use]
  pub fn force_refresh_json(&mut self) -> String {
    to_json(&self.inner.force_refresh())
  }

  /// Completes an in-flight refresh for `epoch` and returns a JSON outcome of `applied: bool`.
  #[must_use]
  pub fn complete_refresh_json(&mut self, epoch: u64, tokens_json: &str) -> String {
    let Ok(tokens) = serde_json::from_str::<OAuthTokens>(tokens_json) else {
      return err_json("Invalid OAuth token JSON.", Some("invalid_input"));
    };
    let applied = matches!(
      self.inner.complete_refresh(epoch, tokens),
      RefreshCompletion::Applied(_)
    );
    ok_json(&applied)
  }

  /// Handles a failed in-flight refresh, returning `true` when it signed the user out.
  pub fn fail_refresh(&mut self, epoch: u64, rejected: bool) -> bool {
    self.inner.fail_refresh(epoch, rejected)
  }

  /// Grants at most one retry per issued token on `401 oauth_expired`.
  pub const fn should_retry_oauth_expired(&mut self) -> bool {
    self.inner.should_retry_oauth_expired()
  }
}

/// Builds the 7TV GraphQL discovery request JSON as a JSON outcome.
#[must_use]
pub fn build_discovery_request_json(mode: &str, page: u32, filter_json: &str) -> String {
  let res = (|| {
    let parsed_mode = parse_discovery_mode(mode)?;
    let filter = serde_json::from_str::<EmoteFilter>(filter_json)
      .map_err(|_err| String::from("Invalid emote filter JSON."))?;
    Ok(build_discovery_request(parsed_mode, page, &filter))
  })();
  result_to_json(res)
}

/// Parses a 7TV v4 GraphQL discovery response under `origin` and returns a JSON outcome.
#[must_use]
pub fn parse_seventv_page_json(raw: &str, origin: &str) -> String {
  let res = (|| {
    let parsed_origin = parse_cdn_origin(origin)?;
    parse_seventv_page(raw, parsed_origin).map_err(str::to_owned)
  })();
  match res {
    Ok(page) => ok_json(&page),
    Err(msg) => err_json(&msg, Some("malformed")),
  }
}

/// Normalizes up to 32 distinct trimmed emote tags from a JSON array.
#[must_use]
pub fn parse_emote_tags_json(raw_json: &str) -> String {
  let Ok(val) = serde_json::from_str::<Value>(raw_json) else {
    return err_json("Invalid tags JSON.", Some("malformed"));
  };
  ok_json(&read_discovery_tags(Some(&val)))
}

/// Validates a demo or server catalog JSON array and returns a JSON outcome.
#[must_use]
pub fn parse_catalog_snapshot_json(raw: &str, mode: &str) -> String {
  let res = (|| {
    let parsed_mode = parse_catalog_mode(mode)?;
    parse_catalog_snapshot(raw, parsed_mode).map_err(str::to_owned)
  })();
  result_to_json(res)
}

/// Validates a full `/app/v1/catalog` payload and preserves message-vs-malformed-entry semantics.
#[must_use]
pub fn parse_server_catalog_json(raw: &str) -> String {
  let Ok(root) = serde_json::from_str::<Value>(raw) else {
    return ok_json(&ServerCatalogOutcomeDto::Message {
      message: String::from("Could not load server emotes."),
    });
  };
  let Some(obj) = root.as_object() else {
    return ok_json(&ServerCatalogOutcomeDto::Message {
      message: String::from("Could not load server emotes."),
    });
  };
  if !obj.get("emotes").is_some_and(Value::is_array) {
    let message = obj
      .get("message")
      .and_then(Value::as_str)
      .unwrap_or("Could not load server emotes.")
      .to_owned();
    return ok_json(&ServerCatalogOutcomeDto::Message { message });
  }
  match parse_server_catalog(raw) {
    Ok(page) => ok_json(&ServerCatalogOutcomeDto::Catalog { page }),
    Err(msg) => err_json(&msg, Some("malformed")),
  }
}

/// Filters `emotes_json` with `filter_json` and returns a JSON outcome.
#[must_use]
pub fn filter_catalog_emotes_json(emotes_json: &str, filter_json: &str) -> String {
  let res = (|| {
    let emotes = serde_json::from_str::<Vec<CatalogEmote>>(emotes_json)
      .map_err(|_err| String::from("Invalid catalog emotes JSON."))?;
    let filter = serde_json::from_str::<EmoteFilter>(filter_json)
      .map_err(|_err| String::from("Invalid emote filter JSON."))?;
    let matched: Vec<CatalogEmote> = emotes
      .into_iter()
      .filter(|emote| filter.matches(emote))
      .collect();
    Ok(matched)
  })();
  result_to_json(res)
}

/// Computes synthetic display tags (`source`, `Animated`/`Static`, `Overlaying`/`Regular`, `Added`)
/// for a serialized `CatalogEmote`.
#[must_use]
pub fn synthetic_tags_json(emote_json: &str) -> String {
  let Ok(emote) = serde_json::from_str::<CatalogEmote>(emote_json) else {
    return err_json("Invalid catalog emote JSON.", Some("invalid_input"));
  };
  let labels: Vec<String> = synthetic_tags(&emote)
    .into_iter()
    .map(str::to_owned)
    .collect();
  ok_json(&labels)
}

/// Resolves discovery emotes against the guild catalog and returns a JSON outcome.
#[must_use]
pub fn resolve_discovery_against_catalog_json(
  discovery_json: &str,
  catalog_json: &str,
  can_compose_discovery: bool,
) -> String {
  let res = (|| {
    let discovery = serde_json::from_str::<Vec<DiscoveryEmote>>(discovery_json)
      .map_err(|_err| String::from("Invalid discovery emotes JSON."))?;
    let catalog = serde_json::from_str::<Vec<CatalogEmote>>(catalog_json)
      .map_err(|_err| String::from("Invalid catalog emotes JSON."))?;
    Ok(resolve_discovery_against_catalog(
      &discovery,
      &catalog,
      can_compose_discovery,
    ))
  })();
  result_to_json(res)
}

/// Host-testable wrapper around [`DiscoveryCache`].
#[derive(Clone, Debug)]
pub struct DiscoveryCacheBridge {
  inner: DiscoveryCache,
}

impl DiscoveryCacheBridge {
  /// Creates an empty discovery cache with `ttl_secs` and `max_entries` cap.
  #[must_use]
  pub const fn new(ttl_secs: u64, max_entries: usize) -> Self {
    Self {
      inner: DiscoveryCache::new(ttl_secs, max_entries),
    }
  }

  /// Advances and returns a new monotonic request ticket.
  pub const fn begin_request(&mut self) -> u64 {
    self.inner.begin_request()
  }

  /// Returns the current monotonic request ticket.
  #[must_use]
  pub const fn ticket(&self) -> u64 {
    self.inner.ticket()
  }

  /// Returns the active discovery emotes serialized as a JSON array.
  #[must_use]
  pub fn active_emotes_json(&self) -> String {
    to_json(&self.inner.active_emotes())
  }

  /// Returns the active 1-based page number (`0` before any load).
  #[must_use]
  pub const fn active_page(&self) -> u32 {
    self.inner.active_page()
  }

  /// Returns whether another page is available after `active_page`.
  #[must_use]
  pub const fn has_more(&self) -> bool {
    self.inner.has_more()
  }

  /// Clears all cached discovery entries.
  pub fn clear(&mut self) {
    self.inner.clear();
  }

  /// Looks up a fresh cached entry and returns a JSON outcome of `Option<Vec<DiscoveryEmote>>`.
  #[must_use]
  pub fn try_apply_cached_json(&mut self, mode: &str, filter_json: &str, now_secs: u64) -> String {
    let res = (|| {
      let parsed_mode = parse_discovery_mode(mode)?;
      let filter = serde_json::from_str::<EmoteFilter>(filter_json)
        .map_err(|_err| String::from("Invalid emote filter JSON."))?;
      let key = DiscoveryCacheKey::from_filter(parsed_mode, &filter);
      Ok(
        self
          .inner
          .try_apply_cached(&key, now_secs)
          .map(str_slice_clone_emotes),
      )
    })();
    result_to_json(res)
  }

  /// Applies a fetched `page_json` when `ticket` matches and returns a JSON outcome of
  /// `Option<Vec<DiscoveryEmote>>`.
  #[must_use]
  pub fn apply_page_json(
    &mut self,
    ticket: u64,
    query_json: &str,
    page_num: u32,
    page_json: &str,
    now_secs: u64,
  ) -> String {
    #[derive(Deserialize)]
    struct QueryDto {
      mode: String,
      #[serde(default)]
      filter: EmoteFilter,
    }
    let res = (|| {
      let query = serde_json::from_str::<QueryDto>(query_json)
        .map_err(|_err| String::from("Invalid discovery query JSON."))?;
      let parsed_mode = parse_discovery_mode(&query.mode)?;
      let page = serde_json::from_str::<DiscoveryPage>(page_json)
        .map_err(|_err| String::from("Invalid discovery page JSON."))?;
      let key = DiscoveryCacheKey::from_filter(parsed_mode, &query.filter);
      Ok(
        self
          .inner
          .apply_page(ticket, key, page_num, &page, now_secs)
          .map(str_slice_clone_emotes),
      )
    })();
    result_to_json(res)
  }
}

fn str_slice_clone_emotes(slice: &[DiscoveryEmote]) -> Vec<DiscoveryEmote> {
  slice.to_vec()
}

/// Computes the bounded watch reconnect delay in milliseconds (`1000..=30000`).
#[must_use]
pub const fn catalog_watch_delay_ms(attempt: u32) -> u64 {
  watch_delay_ms(attempt)
}

/// Converts an HTTP(S) base URL to the `/app/v1/catalog/ws` WebSocket URL as a JSON outcome.
#[must_use]
pub fn catalog_watch_ws_url_json(api_base_url: &str) -> String {
  result_to_json(watch_ws_url(api_base_url).map_err(str::to_owned))
}

/// Host-testable wrapper around [`WatchReducer`].
#[derive(Clone, Debug, Default)]
pub struct WatchReducerBridge {
  inner: WatchReducer,
}

impl WatchReducerBridge {
  /// Creates an idle watch reducer.
  #[must_use]
  pub const fn new() -> Self {
    Self {
      inner: WatchReducer::new(),
    }
  }

  /// Returns the current `WatchStatus` serialized as JSON.
  #[must_use]
  pub fn status_json(&self) -> String {
    to_json(&self.inner.status())
  }

  /// Returns the current reconnect attempt counter.
  #[must_use]
  pub const fn reconnect_attempt(&self) -> u32 {
    self.inner.reconnect_attempt()
  }

  /// Returns whether at least one `watching` confirmation has been seen.
  #[must_use]
  pub const fn connected_before(&self) -> bool {
    self.inner.connected_before()
  }

  /// Advances the watch state machine for `input_json` and returns a JSON outcome of `WatchTransition`.
  #[must_use]
  pub fn step_json(&mut self, input_json: &str) -> String {
    let Some(input) = parse_watch_input(input_json) else {
      return err_json("Invalid watch event input JSON.", Some("invalid_input"));
    };
    ok_json(&self.inner.step(input))
  }
}

/// JSON DTO for [`WatchEventInput`] avoiding nested `#[serde(tag = "type")]` collisions.
#[derive(Deserialize)]
#[serde(tag = "type", rename_all = "snake_case")]
enum WatchInputDto {
  Start,
  TicketIssued { ticket: String },
  TicketRejectedAuth,
  TicketTransientError,
  SocketOpen,
  FrameWatching,
  FrameChanged,
  FrameError { message: String },
  MalformedFrame,
  SocketClosed,
  RetryTimerFired,
  Stop,
}

/// Parses a serialized [`WatchInputDto`] into [`WatchEventInput`].
fn parse_watch_input(input_json: &str) -> Option<WatchEventInput> {
  let dto = serde_json::from_str::<WatchInputDto>(input_json).ok()?;
  Some(match dto {
    WatchInputDto::Start => WatchEventInput::Start,
    WatchInputDto::TicketIssued { ticket } => WatchEventInput::TicketIssued { ticket },
    WatchInputDto::TicketRejectedAuth => WatchEventInput::TicketRejectedAuth,
    WatchInputDto::TicketTransientError => WatchEventInput::TicketTransientError,
    WatchInputDto::SocketOpen => WatchEventInput::SocketOpen,
    WatchInputDto::FrameWatching => WatchEventInput::Frame(WatchEvent::Watching),
    WatchInputDto::FrameChanged => WatchEventInput::Frame(WatchEvent::Changed),
    WatchInputDto::FrameError { message } => WatchEventInput::Frame(WatchEvent::Error { message }),
    WatchInputDto::MalformedFrame => WatchEventInput::MalformedFrame,
    WatchInputDto::SocketClosed => WatchEventInput::SocketClosed,
    WatchInputDto::RetryTimerFired => WatchEventInput::RetryTimerFired,
    WatchInputDto::Stop => WatchEventInput::Stop,
  })
}

/// Host-testable wrapper around [`CatalogSyncState`].
#[derive(Clone, Debug, Default)]
pub struct CatalogSyncBridge {
  inner: CatalogSyncState,
}

impl CatalogSyncBridge {
  /// Creates an empty catalog synchronization state.
  #[must_use]
  pub const fn new() -> Self {
    Self {
      inner: CatalogSyncState::new(),
    }
  }

  /// Returns the active guild ID, if any.
  #[must_use]
  pub fn guild_id(&self) -> Option<String> {
    self.inner.guild_id().map(str::to_owned)
  }

  /// Returns the active catalog epoch.
  #[must_use]
  pub const fn catalog_epoch(&self) -> u64 {
    self.inner.catalog_epoch()
  }

  /// Returns the latest applied catalog epoch, if any.
  #[must_use]
  pub const fn loaded_epoch(&self) -> Option<u64> {
    self.inner.loaded_epoch()
  }

  /// Returns whether a catalog refresh is currently pending.
  #[must_use]
  pub const fn needs_refresh(&self) -> bool {
    self.inner.needs_refresh()
  }

  /// Returns the selected 7TV emote IDs serialized as a JSON array.
  #[must_use]
  pub fn selected_ids_json(&self) -> String {
    to_json(&self.inner.selected_ids())
  }

  /// Returns whether settings have unsaved edits.
  #[must_use]
  pub const fn dirty_settings(&self) -> bool {
    self.inner.dirty_settings()
  }

  /// Returns the pending guild navigation blocked behind `dirty_settings`, if any.
  #[must_use]
  pub fn pending_nav(&self) -> Option<String> {
    self.inner.pending_nav().map(str::to_owned)
  }

  /// Returns the embedded watch status serialized as JSON.
  #[must_use]
  pub fn watch_status_json(&self) -> String {
    to_json(&self.inner.watch().status())
  }

  /// Feeds a watch event JSON into the embedded watch reducer and returns a JSON outcome.
  #[must_use]
  pub fn step_watch_json(&mut self, input_json: &str) -> String {
    let Some(input) = parse_watch_input(input_json) else {
      return err_json("Invalid watch event input JSON.", Some("invalid_input"));
    };
    ok_json(&self.inner.step_watch(input))
  }

  /// Requests switching to `guild_id`, returning `false` if blocked by dirty settings.
  pub fn select_guild(&mut self, guild_id: &str) -> bool {
    self.inner.select_guild(guild_id)
  }

  /// Marks settings as dirty.
  pub const fn edit_settings(&mut self) {
    self.inner.edit_settings();
  }

  /// Clears dirty settings and optionally switches to the deferred guild.
  pub fn save_or_discard_settings(&mut self, proceed_pending: bool) -> Option<String> {
    self.inner.save_or_discard_settings(proceed_pending)
  }

  /// Advances `catalog_epoch` before starting a fresh catalog fetch.
  pub const fn begin_catalog_load(&mut self) -> u64 {
    self.inner.begin_catalog_load()
  }

  /// Applies a fetched `CatalogPage` JSON if `epoch` matches, returning a JSON outcome of `bool`.
  #[must_use]
  pub fn apply_catalog_page_json(&mut self, epoch: u64, page_json: &str) -> String {
    let Ok(page) = serde_json::from_str::<CatalogPage>(page_json) else {
      return err_json("Invalid catalog page JSON.", Some("invalid_input"));
    };
    ok_json(&self.inner.apply_catalog_page(epoch, page))
  }

  /// Marks `epoch` as loaded without replacing an external catalog store.
  pub const fn mark_catalog_loaded(&mut self, epoch: u64) -> bool {
    self.inner.mark_catalog_loaded(epoch)
  }

  /// Toggles selection of `id` up to the 12-item batch cap.
  pub fn toggle_select(&mut self, id: &str) -> bool {
    self.inner.toggle_select(id)
  }

  /// Applies a batch result array JSON and returns a JSON outcome of `BatchSummary`.
  #[must_use]
  pub fn apply_batch_result_json(&mut self, results_json: &str) -> String {
    let Ok(results) = serde_json::from_str::<Vec<EmoteChange>>(results_json) else {
      return err_json("Invalid batch result JSON.", Some("invalid_input"));
    };
    ok_json(&self.inner.apply_batch_result(&results))
  }
}

/// Truncates `typed` to `hint`'s Unicode scalar count during `round` and returns a JSON outcome.
#[must_use]
pub fn limited_guess_json(phase: Option<&str>, hint: Option<&str>, typed: &str) -> String {
  let res = phase.map_or_else(
    || Ok(limited_guess(None, hint, typed)),
    |raw| parse_game_phase(raw).map(|parsed| limited_guess(Some(parsed), hint, typed)),
  );
  result_to_json(res)
}

/// Formats `hint` with spaces between Unicode scalars.
#[must_use]
pub fn format_hint_slots_text(hint: Option<&str>) -> String {
  format_hint_slots(hint)
}

/// Computes the Guess image blur radius for `remaining_secs` out of `round_secs`.
#[must_use]
pub fn guess_blur_radius(remaining_secs: f64, round_secs: f64) -> f64 {
  GameSnapshot::blur_radius(remaining_secs, round_secs)
}

/// Evaluates `isPlaying`, `matchResult`, `rank`, and `blur` for a `GameSnapshot` JSON payload.
#[must_use]
pub fn evaluate_game_snapshot_json(
  snapshot_json: &str,
  user_id: &str,
  blur_remaining_secs: f64,
  blur_length_secs: f64,
) -> String {
  let Ok(snapshot) = serde_json::from_str::<GameSnapshot>(snapshot_json) else {
    return err_json("Invalid game snapshot JSON.", Some("invalid_input"));
  };
  ok_json(&SnapshotEvaluationDto {
    is_playing: snapshot.is_playing(),
    match_result: snapshot.match_result(),
    rank: snapshot.rank_of(user_id),
    blur: GameSnapshot::blur_radius(blur_remaining_secs, blur_length_secs),
  })
}

/// Host-testable wrapper around [`GuessState`].
#[derive(Clone, Debug, Default)]
pub struct GuessStateBridge {
  inner: GuessState,
}

impl GuessStateBridge {
  /// Creates an idle Guess state machine with up to `max_auto_reconnect` retries.
  #[must_use]
  pub fn new(max_auto_reconnect: usize) -> Self {
    Self {
      inner: GuessState::new(max_auto_reconnect),
    }
  }

  /// Returns the current connection generation.
  #[must_use]
  pub const fn generation(&self) -> u64 {
    self.inner.generation()
  }

  /// Returns `true` when connected and joined.
  #[must_use]
  pub const fn connected(&self) -> bool {
    self.inner.connected()
  }

  /// Returns the active or connecting room identifier, if any.
  #[must_use]
  pub fn room(&self) -> Option<String> {
    self.inner.room().map(str::to_owned)
  }

  /// Returns the latest room snapshot serialized as JSON, if any.
  #[must_use]
  pub fn snapshot_json(&self) -> Option<String> {
    self.inner.snapshot().map(to_json)
  }

  /// Returns the signed-in user ID for the active room, if known.
  #[must_use]
  pub fn user_id(&self) -> Option<String> {
    self.inner.user_id().map(str::to_owned)
  }

  /// Returns the current draft guess text.
  #[must_use]
  pub fn draft(&self) -> String {
    self.inner.draft().to_owned()
  }

  /// Returns `true` if the last guess in the active round was rejected.
  #[must_use]
  pub const fn was_wrong(&self) -> bool {
    self.inner.was_wrong()
  }

  /// Returns the latest terminal notice, if any.
  #[must_use]
  pub fn notice(&self) -> Option<String> {
    self.inner.notice().map(str::to_owned)
  }

  /// Returns the current automatic reconnect attempt count.
  #[must_use]
  pub const fn reconnect_attempt(&self) -> usize {
    self.inner.reconnect_attempt()
  }

  /// Returns the configured maximum number of automatic reconnects.
  #[must_use]
  pub const fn max_auto_reconnect(&self) -> usize {
    self.inner.max_auto_reconnect()
  }

  /// Returns `true` when a match is currently running.
  #[must_use]
  pub fn is_playing(&self) -> bool {
    self.inner.is_playing()
  }

  /// Returns `true` when leaving now would abandon an active connected match.
  #[must_use]
  pub fn needs_leave_confirmation(&self) -> bool {
    self.inner.needs_leave_confirmation()
  }

  /// Starts joining `room` and returns the emitted `Vec<GuessEffect>` serialized as JSON.
  pub fn begin_join_json(&mut self, room: &str) -> String {
    to_json(&self.inner.begin_join(room))
  }

  /// Handles an initial join failure before the socket ever joined.
  pub fn join_failed(&mut self, msg: &str) -> Option<u64> {
    self.inner.join_failed(msg)
  }

  /// Marks the room connection as open and joined.
  pub fn joined(&mut self, room: &str, user_id: Option<String>) {
    self.inner.joined(room, user_id);
  }

  /// Applies an incoming `GameMessage` JSON for `generation` and returns a JSON outcome of
  /// `Vec<GuessEffect>`.
  #[must_use]
  pub fn on_message_json(&mut self, generation: u64, msg_json: &str) -> String {
    let Ok(msg) = serde_json::from_str::<GameMessage>(msg_json) else {
      return err_json("Invalid game message JSON.", Some("invalid_input"));
    };
    ok_json(&self.inner.on_message(generation, msg))
  }

  /// Updates the draft guess, truncating to the active round's hint length.
  pub fn set_draft(&mut self, text: &str) {
    self.inner.set_draft(text);
  }

  /// Validates and consumes the current draft for submission.
  pub fn prepare_submit(&mut self) -> Option<String> {
    self.inner.prepare_submit()
  }

  /// Handles an unexpected socket disconnect for `generation`.
  pub fn on_disconnect(&mut self, generation: u64, reason: &str) -> Option<u64> {
    self.inner.on_disconnect(generation, reason)
  }

  /// Returns `true` when an automatic reconnect timer firing should trigger a rejoin.
  #[must_use]
  pub const fn retry_timer(&self) -> bool {
    self.inner.retry_timer()
  }

  /// Leaves the room and returns emitted `Vec<GuessEffect>` serialized as JSON.
  pub fn leave_json(&mut self) -> String {
    to_json(&self.inner.leave())
  }
}
