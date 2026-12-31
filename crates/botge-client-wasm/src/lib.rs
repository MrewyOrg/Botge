//! WebAssembly bindings exposing `botge_client_core` to the Botge Activity and Chrome extension.

#![expect(
  clippy::missing_const_for_fn,
  clippy::needless_pass_by_value,
  reason = "#[wasm_bindgen] forbids const fn and requires owned Option<String> parameters"
)]

pub mod bridge;

#[cfg(test)]
mod tests;

use bridge::{
  AuthSessionBridge, CatalogSyncBridge, DiscoveryCacheBridge, GuessStateBridge, WatchReducerBridge,
};
use wasm_bindgen::prelude::wasm_bindgen;

/// Validates a 7TV emote or set ID (24 ASCII hex chars or 26 ASCII alphanumeric chars).
#[wasm_bindgen]
#[must_use]
pub fn is_valid_seventv_id(id: &str) -> bool {
  bridge::valid_seventv_id(id)
}

/// Extracts a validated 7TV emote ID from a `https://7tv.app/emotes/<id>` URL.
#[wasm_bindgen]
#[must_use]
pub fn parse_seventv_emote_url(raw: &str) -> Option<String> {
  bridge::seventv_emote_url_id(raw)
}

/// Validates a Discord numeric snowflake string and returns a JSON outcome.
#[wasm_bindgen]
#[must_use]
pub fn validate_snowflake(raw: &str, label: &str) -> String {
  bridge::validate_snowflake_json(raw, label)
}

/// Returns `true` when `raw` is a valid 17..=20-digit Discord snowflake ID.
#[wasm_bindgen]
#[must_use]
pub fn is_valid_discord_id(raw: &str) -> bool {
  bridge::valid_discord_id(raw)
}

/// Validates a bearer token (`1..=2048` permitted ASCII characters).
#[wasm_bindgen]
#[must_use]
pub fn is_valid_bearer_token(raw: &str) -> bool {
  bridge::valid_bearer_token(raw)
}

/// Normalizes a Botge server base URL under `policy` (`strict` or `extension`) as JSON.
#[wasm_bindgen]
#[must_use]
pub fn normalize_api_base_url(raw: &str, policy: &str) -> String {
  bridge::normalize_api_base_url_json(raw, policy)
}

/// Normalizes a border hex color input and returns a JSON outcome.
#[wasm_bindgen]
#[must_use]
pub fn normalize_border_hex(raw: &str) -> String {
  bridge::normalize_border_hex_json(raw)
}

/// Converts a border hex color into CSS `#rrggbb`, or `None` when empty or invalid.
#[wasm_bindgen]
#[must_use]
pub fn border_css_hex(server_hex: &str) -> Option<String> {
  bridge::border_css_hex_opt(server_hex)
}

/// Returns `true` when `token` is eligible as a `/emote-compose` token.
#[wasm_bindgen]
#[must_use]
pub fn is_compose_token(token: &str) -> bool {
  bridge::compose_token_valid(token)
}

/// Returns `true` when `token` is a valid round-image token.
#[wasm_bindgen]
#[must_use]
pub fn is_valid_game_image_token(token: &str) -> bool {
  bridge::game_image_token_valid(token)
}

/// Resolves a `/7tv-cdn/...` path under `policy` (`preserve_extension` or `force_gif_or_png`).
#[wasm_bindgen]
#[must_use]
pub fn resolve_cdn_image_url(path: &str, policy: &str, animated: bool) -> String {
  bridge::resolve_cdn_image_url_json(path, policy, animated)
}

/// Parses a Guess room code and returns JSON `{ code, instanceId }`, or `None` if invalid.
#[wasm_bindgen]
#[must_use]
pub fn parse_game_room_code(raw: &str) -> Option<String> {
  bridge::parse_game_room_code_json(raw)
}

/// Derives a 6-character Guess room code from 6 random bytes and returns a JSON outcome.
#[wasm_bindgen]
#[must_use]
pub fn room_code_from_random_bytes(bytes: &[u8]) -> String {
  bridge::room_code_from_random_bytes_json(bytes)
}

/// Maps an HTTP error status and body to serialized `ApiError` JSON.
#[wasm_bindgen]
#[must_use]
pub fn map_http_error(status: u16, body: &str) -> String {
  bridge::map_http_error_json(status, body)
}

/// Validates and decodes a `POST /app/v1/guilds` JSON response.
#[wasm_bindgen]
#[must_use]
pub fn parse_guilds_response(raw: &str) -> String {
  bridge::parse_guilds_response_json(raw)
}

/// Validates and decodes a `POST /app/v1/catalog` JSON response.
#[wasm_bindgen]
#[must_use]
pub fn parse_catalog_page(raw: &str) -> String {
  bridge::parse_catalog_page_json(raw)
}

/// Validates and decodes a `POST /app/v1/emotes` JSON response.
#[wasm_bindgen]
#[must_use]
pub fn parse_add_emote_response(raw: &str) -> String {
  bridge::parse_add_emote_response_json(raw)
}

/// Validates and decodes a `POST /app/v1/emotes/remove` JSON response.
#[wasm_bindgen]
#[must_use]
pub fn parse_remove_emote_response(raw: &str) -> String {
  bridge::parse_remove_emote_response_json(raw)
}

/// Validates a `POST /app/v1/emotes/batch` array against `requested_ids_json`.
#[wasm_bindgen]
#[must_use]
pub fn parse_emote_changes(raw: &str, requested_ids_json: &str) -> String {
  bridge::parse_emote_changes_json(raw, requested_ids_json)
}

/// Strictly decodes a `POST /app/v1/emotes/batch` JSON array into `Vec<EmoteChange>`.
#[wasm_bindgen]
#[must_use]
pub fn parse_emote_changes_strict(raw: &str) -> String {
  bridge::parse_emote_changes_strict_json(raw)
}

/// Validates and decodes a `VoiceSettingsResponse` JSON payload.
#[wasm_bindgen]
#[must_use]
pub fn parse_voice_settings_response(raw: &str) -> String {
  bridge::parse_voice_settings_response_json(raw)
}

/// Validates and decodes an `EmoteSettingsResponse` JSON payload.
#[wasm_bindgen]
#[must_use]
pub fn parse_emote_settings_response(raw: &str) -> String {
  bridge::parse_emote_settings_response_json(raw)
}

/// Validates and decodes a `BorderResponse` JSON payload.
#[wasm_bindgen]
#[must_use]
pub fn parse_border_response(raw: &str) -> String {
  bridge::parse_border_response_json(raw)
}

/// Validates and decodes a `CatalogHistoryResponse` JSON payload.
#[wasm_bindgen]
#[must_use]
pub fn parse_catalog_history_response(raw: &str) -> String {
  bridge::parse_catalog_history_response_json(raw)
}

/// Validates and decodes a `CatalogPreview` JSON payload.
#[wasm_bindgen]
#[must_use]
pub fn parse_catalog_preview(raw: &str) -> String {
  bridge::parse_catalog_preview_json(raw)
}

/// Validates and decodes a `RestoredCatalogResponse` JSON payload.
#[wasm_bindgen]
#[must_use]
pub fn parse_restored_catalog_response(raw: &str) -> String {
  bridge::parse_restored_catalog_response_json(raw)
}

/// Validates and decodes a `WatchTicket` JSON payload.
#[wasm_bindgen]
#[must_use]
pub fn parse_watch_ticket(raw: &str) -> String {
  bridge::parse_watch_ticket_json(raw)
}

/// Validates and decodes a `WatchEvent` JSON frame.
#[wasm_bindgen]
#[must_use]
pub fn parse_watch_event(raw: &str) -> String {
  bridge::parse_watch_event_json(raw)
}

/// Validates and decodes a `GameTicket` JSON payload.
#[wasm_bindgen]
#[must_use]
pub fn parse_game_ticket(raw: &str) -> String {
  bridge::parse_game_ticket_json(raw)
}

/// Validates and decodes a `GameMessage` JSON frame.
#[wasm_bindgen]
#[must_use]
pub fn parse_game_message(raw: &str) -> String {
  bridge::parse_game_message_json(raw)
}

/// Parses a Discord `/oauth2/token` HTTP response into a JSON outcome.
#[wasm_bindgen]
#[must_use]
pub fn parse_discord_token_response(status: u16, body: &str, now_secs: u64) -> String {
  bridge::parse_discord_token_response_json(status, body, now_secs)
}

/// Parses an Activity `/botge-api/auth` HTTP response into a JSON outcome.
#[wasm_bindgen]
#[must_use]
pub fn parse_activity_access_token(status: u16, body: &str, now_ms: u64) -> String {
  bridge::parse_activity_access_token_json(status, body, now_ms)
}

/// Encodes `bytes` as unpadded base64url.
#[wasm_bindgen]
#[must_use]
pub fn base64url_no_pad(bytes: &[u8]) -> String {
  bridge::encode_base64url_no_pad(bytes)
}

/// Constant-time string comparison.
#[wasm_bindgen]
#[must_use]
pub fn constant_time_eq(left: &str, right: &str) -> bool {
  bridge::constant_time_str_eq(left, right)
}

/// Checks whether a token expiring at `expires_at` is expiring at `now_secs` within `margin_secs`.
#[wasm_bindgen]
#[must_use]
pub fn is_token_expiring(expires_at: u64, now_secs: u64, margin_secs: u64) -> bool {
  bridge::token_expiring(expires_at, now_secs, margin_secs)
}

/// Builds a Discord `OAuth2` PKCE authorization URL and returns a JSON outcome.
#[wasm_bindgen]
#[must_use]
pub fn build_authorize_url(
  authorize_endpoint: &str,
  client_id: &str,
  redirect_uri: &str,
  code_challenge: &str,
  state: &str,
) -> String {
  bridge::build_authorize_url_json(
    authorize_endpoint,
    client_id,
    redirect_uri,
    code_challenge,
    state,
  )
}

/// Builds the JSON array of `[key, value]` pairs for authorization-code token exchange.
#[wasm_bindgen]
#[must_use]
pub fn build_token_exchange_form(
  client_id: &str,
  code: &str,
  redirect_uri: &str,
  code_verifier: &str,
) -> String {
  bridge::build_token_exchange_form_json(client_id, code, redirect_uri, code_verifier)
}

/// Builds the JSON array of `[key, value]` pairs for refresh-token renewal.
#[wasm_bindgen]
#[must_use]
pub fn build_refresh_form(client_id: &str, refresh_token: &str) -> String {
  bridge::build_refresh_form_json(client_id, refresh_token)
}

/// Builds the JSON array of `[key, value]` pairs for token revocation.
#[wasm_bindgen]
#[must_use]
pub fn build_revoke_form(client_id: &str, access_token: &str) -> String {
  bridge::build_revoke_form_json(client_id, access_token)
}

/// Validates a Discord OAuth redirect URL against `expected_state` and returns a JSON outcome.
#[wasm_bindgen]
#[must_use]
pub fn validate_oauth_callback(redirect_url: &str, expected_state: &str) -> String {
  bridge::validate_oauth_callback_json(redirect_url, expected_state)
}

/// WebAssembly handle for `AuthSessionReducer`.
#[wasm_bindgen]
#[derive(Clone, Debug)]
pub struct WasmAuthSession {
  inner: AuthSessionBridge,
}

#[wasm_bindgen]
impl WasmAuthSession {
  /// Creates an empty signed-out session reducer with `margin_secs` renewal margin.
  #[wasm_bindgen(constructor)]
  #[must_use]
  pub fn new(margin_secs: u64) -> Self {
    Self {
      inner: AuthSessionBridge::new(margin_secs),
    }
  }

  /// Returns `true` when tokens are currently held.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn is_signed_in(&self) -> bool {
    self.inner.is_signed_in()
  }

  /// Returns the current session epoch.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn epoch(&self) -> u64 {
    self.inner.epoch()
  }

  /// Returns the current tokens serialized as JSON, if signed in.
  #[must_use]
  pub fn tokens_json(&self) -> Option<String> {
    self.inner.tokens_json()
  }

  /// Installs fresh tokens serialized as JSON and returns a JSON outcome.
  #[must_use]
  pub fn sign_in(&mut self, tokens_json: &str) -> String {
    self.inner.sign_in_json(tokens_json)
  }

  /// Clears stored tokens and returns the previous access token (if any).
  pub fn sign_out(&mut self) -> Option<String> {
    self.inner.sign_out()
  }

  /// Checks token validity or starts/coalesces a refresh, returning `EnsureTokenOutcome` JSON.
  #[must_use]
  pub fn ensure_valid_token(&mut self, now_secs: u64) -> String {
    self.inner.ensure_valid_token_json(now_secs)
  }

  /// Forces an immediate refresh after `401 oauth_expired`, returning `EnsureTokenOutcome` JSON.
  #[must_use]
  pub fn force_refresh(&mut self) -> String {
    self.inner.force_refresh_json()
  }

  /// Completes an in-flight refresh for `epoch` and returns a JSON outcome of `applied: bool`.
  #[must_use]
  pub fn complete_refresh(&mut self, epoch: u64, tokens_json: &str) -> String {
    self.inner.complete_refresh_json(epoch, tokens_json)
  }

  /// Handles a failed in-flight refresh, returning `true` when it signed the user out.
  pub fn fail_refresh(&mut self, epoch: u64, rejected: bool) -> bool {
    self.inner.fail_refresh(epoch, rejected)
  }

  /// Grants at most one retry per issued token on `401 oauth_expired`.
  pub fn should_retry_oauth_expired(&mut self) -> bool {
    self.inner.should_retry_oauth_expired()
  }
}

/// Builds the 7TV GraphQL discovery request JSON as a JSON outcome.
#[wasm_bindgen]
#[must_use]
pub fn build_discovery_request(mode: &str, page: u32, filter_json: &str) -> String {
  bridge::build_discovery_request_json(mode, page, filter_json)
}

/// Parses a 7TV v4 GraphQL discovery response under `origin` (`relative_proxy` or `absolute_cdn`).
#[wasm_bindgen]
#[must_use]
pub fn parse_seventv_page(raw: &str, origin: &str) -> String {
  bridge::parse_seventv_page_json(raw, origin)
}

/// Normalizes up to 32 distinct trimmed emote tags from a JSON array.
#[wasm_bindgen]
#[must_use]
pub fn parse_emote_tags(raw_json: &str) -> String {
  bridge::parse_emote_tags_json(raw_json)
}

/// Validates a demo or server catalog JSON array and returns a JSON outcome.
#[wasm_bindgen]
#[must_use]
pub fn parse_catalog_snapshot(raw: &str, mode: &str) -> String {
  bridge::parse_catalog_snapshot_json(raw, mode)
}

/// Validates a full `/app/v1/catalog` payload and returns a JSON outcome.
#[wasm_bindgen]
#[must_use]
pub fn parse_server_catalog(raw: &str) -> String {
  bridge::parse_server_catalog_json(raw)
}

/// Filters `emotes_json` with `filter_json` and returns a JSON outcome.
#[wasm_bindgen]
#[must_use]
pub fn filter_catalog_emotes(emotes_json: &str, filter_json: &str) -> String {
  bridge::filter_catalog_emotes_json(emotes_json, filter_json)
}

/// Computes synthetic display tags for a serialized `CatalogEmote`.
#[wasm_bindgen]
#[must_use]
pub fn synthetic_tags(emote_json: &str) -> String {
  bridge::synthetic_tags_json(emote_json)
}

/// Resolves discovery emotes against the guild catalog and returns a JSON outcome.
#[wasm_bindgen]
#[must_use]
pub fn resolve_discovery_against_catalog(
  discovery_json: &str,
  catalog_json: &str,
  can_compose_discovery: bool,
) -> String {
  bridge::resolve_discovery_against_catalog_json(
    discovery_json,
    catalog_json,
    can_compose_discovery,
  )
}

/// WebAssembly handle for `DiscoveryCache`.
#[wasm_bindgen]
#[derive(Clone, Debug)]
pub struct WasmDiscoveryCache {
  inner: DiscoveryCacheBridge,
}

#[wasm_bindgen]
impl WasmDiscoveryCache {
  /// Creates an empty discovery cache with `ttl_secs` and `max_entries` cap.
  #[wasm_bindgen(constructor)]
  #[must_use]
  pub fn new(ttl_secs: u64, max_entries: usize) -> Self {
    Self {
      inner: DiscoveryCacheBridge::new(ttl_secs, max_entries),
    }
  }

  /// Advances and returns a new monotonic request ticket.
  pub fn begin_request(&mut self) -> u64 {
    self.inner.begin_request()
  }

  /// Returns the current monotonic request ticket.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn ticket(&self) -> u64 {
    self.inner.ticket()
  }

  /// Returns the active discovery emotes serialized as a JSON array.
  #[must_use]
  pub fn active_emotes_json(&self) -> String {
    self.inner.active_emotes_json()
  }

  /// Returns the active 1-based page number (`0` before any load).
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn active_page(&self) -> u32 {
    self.inner.active_page()
  }

  /// Returns whether another page is available after `active_page`.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn has_more(&self) -> bool {
    self.inner.has_more()
  }

  /// Clears all cached discovery entries.
  pub fn clear(&mut self) {
    self.inner.clear();
  }

  /// Looks up a fresh cached entry and returns a JSON outcome of `Option<Vec<DiscoveryEmote>>`.
  #[must_use]
  pub fn try_apply_cached(&mut self, mode: &str, filter_json: &str, now_secs: u64) -> String {
    self
      .inner
      .try_apply_cached_json(mode, filter_json, now_secs)
  }

  /// Applies a fetched `page_json` when `ticket` matches and returns a JSON outcome.
  #[must_use]
  pub fn apply_page(
    &mut self,
    ticket: u64,
    query_json: &str,
    page_num: u32,
    page_json: &str,
    now_secs: u64,
  ) -> String {
    self
      .inner
      .apply_page_json(ticket, query_json, page_num, page_json, now_secs)
  }
}

/// Computes the bounded watch reconnect delay in milliseconds (`1000..=30000`).
#[wasm_bindgen]
#[must_use]
pub fn watch_delay_ms(attempt: u32) -> u64 {
  bridge::catalog_watch_delay_ms(attempt)
}

/// Converts an HTTP(S) base URL to the `/app/v1/catalog/ws` WebSocket URL as a JSON outcome.
#[wasm_bindgen]
#[must_use]
pub fn watch_ws_url(api_base_url: &str) -> String {
  bridge::catalog_watch_ws_url_json(api_base_url)
}

/// WebAssembly handle for `WatchReducer`.
#[wasm_bindgen]
#[derive(Clone, Debug, Default)]
pub struct WasmWatchReducer {
  inner: WatchReducerBridge,
}

#[wasm_bindgen]
impl WasmWatchReducer {
  /// Creates an idle watch reducer.
  #[wasm_bindgen(constructor)]
  #[must_use]
  pub fn new() -> Self {
    Self {
      inner: WatchReducerBridge::new(),
    }
  }

  /// Returns the current `WatchStatus` serialized as JSON.
  #[must_use]
  pub fn status_json(&self) -> String {
    self.inner.status_json()
  }

  /// Returns the current reconnect attempt counter.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn reconnect_attempt(&self) -> u32 {
    self.inner.reconnect_attempt()
  }

  /// Returns whether at least one `watching` confirmation has been seen.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn connected_before(&self) -> bool {
    self.inner.connected_before()
  }

  /// Advances the watch state machine for `input_json` and returns a JSON outcome.
  #[must_use]
  pub fn step(&mut self, input_json: &str) -> String {
    self.inner.step_json(input_json)
  }
}

/// WebAssembly handle for `CatalogSyncState`.
#[wasm_bindgen]
#[derive(Clone, Debug, Default)]
pub struct WasmCatalogSyncState {
  inner: CatalogSyncBridge,
}

#[wasm_bindgen]
impl WasmCatalogSyncState {
  /// Creates an empty catalog synchronization state.
  #[wasm_bindgen(constructor)]
  #[must_use]
  pub fn new() -> Self {
    Self {
      inner: CatalogSyncBridge::new(),
    }
  }

  /// Returns the active guild ID, if any.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn guild_id(&self) -> Option<String> {
    self.inner.guild_id()
  }

  /// Returns the active catalog epoch.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn catalog_epoch(&self) -> u64 {
    self.inner.catalog_epoch()
  }

  /// Returns the latest applied catalog epoch, if any.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn loaded_epoch(&self) -> Option<u64> {
    self.inner.loaded_epoch()
  }

  /// Returns whether a catalog refresh is currently pending.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn needs_refresh(&self) -> bool {
    self.inner.needs_refresh()
  }

  /// Returns the selected 7TV emote IDs serialized as a JSON array.
  #[must_use]
  pub fn selected_ids_json(&self) -> String {
    self.inner.selected_ids_json()
  }

  /// Returns whether settings have unsaved edits.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn dirty_settings(&self) -> bool {
    self.inner.dirty_settings()
  }

  /// Returns the pending guild navigation blocked behind `dirty_settings`, if any.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn pending_nav(&self) -> Option<String> {
    self.inner.pending_nav()
  }

  /// Returns the embedded watch status serialized as JSON.
  #[must_use]
  pub fn watch_status_json(&self) -> String {
    self.inner.watch_status_json()
  }

  /// Feeds a watch event JSON into the embedded watch reducer and returns a JSON outcome.
  #[must_use]
  pub fn step_watch(&mut self, input_json: &str) -> String {
    self.inner.step_watch_json(input_json)
  }

  /// Requests switching to `guild_id`, returning `false` if blocked by dirty settings.
  pub fn select_guild(&mut self, guild_id: &str) -> bool {
    self.inner.select_guild(guild_id)
  }

  /// Marks settings as dirty.
  pub fn edit_settings(&mut self) {
    self.inner.edit_settings();
  }

  /// Clears dirty settings and optionally switches to the deferred guild.
  pub fn save_or_discard_settings(&mut self, proceed_pending: bool) -> Option<String> {
    self.inner.save_or_discard_settings(proceed_pending)
  }

  /// Advances `catalog_epoch` before starting a fresh catalog fetch.
  pub fn begin_catalog_load(&mut self) -> u64 {
    self.inner.begin_catalog_load()
  }

  /// Applies a fetched `CatalogPage` JSON if `epoch` matches, returning a JSON outcome.
  #[must_use]
  pub fn apply_catalog_page(&mut self, epoch: u64, page_json: &str) -> String {
    self.inner.apply_catalog_page_json(epoch, page_json)
  }

  /// Marks `epoch` as loaded without replacing an external catalog store.
  pub fn mark_catalog_loaded(&mut self, epoch: u64) -> bool {
    self.inner.mark_catalog_loaded(epoch)
  }

  /// Toggles selection of `id` up to the 12-item batch cap.
  pub fn toggle_select(&mut self, id: &str) -> bool {
    self.inner.toggle_select(id)
  }

  /// Applies a batch result array JSON and returns a JSON outcome of `BatchSummary`.
  #[must_use]
  pub fn apply_batch_result(&mut self, results_json: &str) -> String {
    self.inner.apply_batch_result_json(results_json)
  }
}

/// Truncates `typed` to `hint`'s Unicode scalar count during `round` and returns a JSON outcome.
#[wasm_bindgen]
#[must_use]
pub fn limited_guess(phase: Option<String>, hint: Option<String>, typed: &str) -> String {
  bridge::limited_guess_json(phase.as_deref(), hint.as_deref(), typed)
}

/// Formats `hint` with spaces between Unicode scalars.
#[wasm_bindgen]
#[must_use]
pub fn format_hint_slots(hint: Option<String>) -> String {
  bridge::format_hint_slots_text(hint.as_deref())
}

/// Computes the Guess image blur radius for `remaining_secs` out of `round_secs`.
#[wasm_bindgen]
#[must_use]
pub fn blur_radius(remaining_secs: f64, round_secs: f64) -> f64 {
  bridge::guess_blur_radius(remaining_secs, round_secs)
}

/// Evaluates `isPlaying`, `matchResult`, `rank`, and `blur` for a `GameSnapshot` JSON payload.
#[wasm_bindgen]
#[must_use]
pub fn evaluate_game_snapshot(
  snapshot_json: &str,
  user_id: &str,
  blur_remaining_secs: f64,
  blur_length_secs: f64,
) -> String {
  bridge::evaluate_game_snapshot_json(
    snapshot_json,
    user_id,
    blur_remaining_secs,
    blur_length_secs,
  )
}

/// WebAssembly handle for `GuessState`.
#[wasm_bindgen]
#[derive(Clone, Debug, Default)]
pub struct WasmGuessState {
  inner: GuessStateBridge,
}

#[wasm_bindgen]
impl WasmGuessState {
  /// Creates an idle Guess state machine with up to `max_auto_reconnect` retries.
  #[wasm_bindgen(constructor)]
  #[must_use]
  pub fn new(max_auto_reconnect: usize) -> Self {
    Self {
      inner: GuessStateBridge::new(max_auto_reconnect),
    }
  }

  /// Returns the current connection generation.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn generation(&self) -> u64 {
    self.inner.generation()
  }

  /// Returns `true` when connected and joined.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn connected(&self) -> bool {
    self.inner.connected()
  }

  /// Returns the active or connecting room identifier, if any.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn room(&self) -> Option<String> {
    self.inner.room()
  }

  /// Returns the latest room snapshot serialized as JSON, if any.
  #[must_use]
  pub fn snapshot_json(&self) -> Option<String> {
    self.inner.snapshot_json()
  }

  /// Returns the signed-in user ID for the active room, if known.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn user_id(&self) -> Option<String> {
    self.inner.user_id()
  }

  /// Returns the current draft guess text.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn draft(&self) -> String {
    self.inner.draft()
  }

  /// Returns `true` if the last guess in the active round was rejected.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn was_wrong(&self) -> bool {
    self.inner.was_wrong()
  }

  /// Returns the latest terminal notice, if any.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn notice(&self) -> Option<String> {
    self.inner.notice()
  }

  /// Returns the current automatic reconnect attempt count.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn reconnect_attempt(&self) -> usize {
    self.inner.reconnect_attempt()
  }

  /// Returns the configured maximum number of automatic reconnects.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn max_auto_reconnect(&self) -> usize {
    self.inner.max_auto_reconnect()
  }

  /// Returns `true` when a match is currently running.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn is_playing(&self) -> bool {
    self.inner.is_playing()
  }

  /// Returns `true` when leaving now would abandon an active connected match.
  #[wasm_bindgen(getter)]
  #[must_use]
  pub fn needs_leave_confirmation(&self) -> bool {
    self.inner.needs_leave_confirmation()
  }

  /// Starts joining `room` and returns emitted `Vec<GuessEffect>` serialized as JSON.
  pub fn begin_join(&mut self, room: &str) -> String {
    self.inner.begin_join_json(room)
  }

  /// Handles an initial join failure before the socket ever joined.
  pub fn join_failed(&mut self, msg: &str) -> Option<u64> {
    self.inner.join_failed(msg)
  }

  /// Marks the room connection as open and joined.
  pub fn joined(&mut self, room: &str, user_id: Option<String>) {
    self.inner.joined(room, user_id);
  }

  /// Applies an incoming `GameMessage` JSON for `generation` and returns a JSON outcome.
  #[must_use]
  pub fn on_message(&mut self, generation: u64, msg_json: &str) -> String {
    self.inner.on_message_json(generation, msg_json)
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
  pub fn retry_timer(&self) -> bool {
    self.inner.retry_timer()
  }

  /// Leaves the room and returns emitted `Vec<GuessEffect>` serialized as JSON.
  pub fn leave(&mut self) -> String {
    self.inner.leave_json()
  }
}
