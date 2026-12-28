//! Bounded HTTP clients for Botge's `/app/v1` companion API and 7TV v4 GraphQL discovery.

use std::{fmt, time::Duration};

use reqwest::{Client, StatusCode, header, redirect::Policy};
use serde::{Serialize, de::DeserializeOwned};
use url::Url;

use crate::wire::{
  AddEmoteResponse, ApiErrorBody, BorderResponse, CatalogHistoryResponse, CatalogPage,
  CatalogPreview, ChangeEmoteRequest, ChangeEmotesRequest, ConfirmRestoreRequest, DiscoveryMode,
  DiscoveryPage, EmoteAction, EmoteChange, EmoteFilter, EmoteSettingsResponse, GuildEmotesPayload,
  GuildRequest, GuildsResponse, MAX_BATCH_EMOTES, PreviewRevisionRequest, RemoveEmoteResponse,
  RestoredCatalogResponse, SaveBorderRequest, SaveEmoteSettingsRequest, SaveVoiceSettingsRequest,
  VoiceSettings, VoiceSettingsResponse, WatchTicket, build_discovery_request, parse_seventv_page,
};

/// Public 7TV v4 GraphQL discovery endpoint.
pub const SEVENTV_GQL_ENDPOINT: &str = "https://7tv.io/v4/gql";
/// Request timeout applied to API and 7TV HTTP calls.
const API_TIMEOUT: Duration = Duration::from_secs(20);
/// Maximum JSON response body size accepted from `/app/v1` or 7TV (4 MiB).
const MAX_API_BYTES: usize = 4 * 1024 * 1024;
/// Maximum raw emote image payload accepted during download (8 MiB).
pub const MAX_MEDIA_BYTES: usize = 8 * 1024 * 1024;

/// Typed error returned by [`BotgeClient`] and [`SevenTvClient`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ApiError {
  /// The bearer token expired or was rejected (`code == "oauth_expired"` or HTTP 401).
  OAuthExpired(String),
  /// Request validation failed (HTTP 400).
  InvalidInput(String),
  /// Caller lacks permission for the operation (HTTP 403).
  Forbidden(String),
  /// Resource was not found (HTTP 404).
  NotFound(String),
  /// Conflict with existing guild state or concurrent edit (HTTP 409).
  Conflict(String),
  /// Rate or concurrency limit reached (HTTP 429).
  RateLimited(String),
  /// Server or upstream is temporarily unavailable (HTTP 5xx).
  Unavailable(String),
  /// Network, timeout, or redirect failure.
  Network(String),
  /// Malformed, oversized, or non-JSON response payload.
  Malformed(String),
}

impl ApiError {
  /// Returns `true` when renewing the OAuth token and retrying once may recover.
  #[must_use]
  pub const fn is_oauth_expired(&self) -> bool {
    matches!(self, Self::OAuthExpired(_))
  }

  /// Returns a concise user-facing error message.
  #[must_use]
  pub fn message(&self) -> &str {
    match self {
      Self::OAuthExpired(msg)
      | Self::InvalidInput(msg)
      | Self::Forbidden(msg)
      | Self::NotFound(msg)
      | Self::Conflict(msg)
      | Self::RateLimited(msg)
      | Self::Unavailable(msg)
      | Self::Network(msg)
      | Self::Malformed(msg) => msg,
    }
  }
}

impl fmt::Display for ApiError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(self.message())
  }
}

impl std::error::Error for ApiError {}

/// Builds a bounded HTTP client with redirects disabled.
///
/// # Errors
///
/// Returns [`ApiError::Network`] if the TLS/HTTP client cannot be initialized.
fn build_http_client() -> Result<Client, ApiError> {
  Client::builder()
    .redirect(Policy::none())
    .timeout(API_TIMEOUT)
    .user_agent(concat!("botge-tui/", env!("CARGO_PKG_VERSION")))
    .build()
    .map_err(|err| ApiError::Network(format!("Failed to initialize HTTP client: {err}")))
}

/// Reads an HTTP response body up to `max_bytes`.
///
/// # Errors
///
/// Returns [`ApiError::Network`] on transport errors or [`ApiError::Malformed`] when the body
/// exceeds `max_bytes`.
async fn read_bounded(
  response: &mut reqwest::Response,
  max_bytes: usize,
) -> Result<Vec<u8>, ApiError> {
  let mut buf = Vec::new();
  while let Some(chunk) = response
    .chunk()
    .await
    .map_err(|err| ApiError::Network(format!("Failed reading response: {err}")))?
  {
    if buf.len().saturating_add(chunk.len()) > max_bytes {
      return Err(ApiError::Malformed(
        "Server response exceeded maximum allowed size.".to_owned(),
      ));
    }
    buf.extend_from_slice(&chunk);
  }
  Ok(buf)
}

/// Maps a non-success HTTP status and optional JSON error body to [`ApiError`].
fn map_status_error(status: StatusCode, body: &[u8]) -> ApiError {
  let parsed = serde_json::from_slice::<ApiErrorBody>(body).ok();
  let code = parsed.as_ref().and_then(|err| err.code.as_deref());
  let msg = parsed
    .as_ref()
    .map(|err| err.message.clone())
    .filter(|text| !text.trim().is_empty())
    .unwrap_or_else(|| format!("Botge returned HTTP {status}."));

  if code == Some("oauth_expired") || status == StatusCode::UNAUTHORIZED {
    return ApiError::OAuthExpired(msg);
  }
  match status {
    StatusCode::BAD_REQUEST => ApiError::InvalidInput(msg),
    StatusCode::FORBIDDEN => ApiError::Forbidden(msg),
    StatusCode::NOT_FOUND => ApiError::NotFound(msg),
    StatusCode::CONFLICT => ApiError::Conflict(msg),
    StatusCode::TOO_MANY_REQUESTS => ApiError::RateLimited(msg),
    s if s.is_server_error() => ApiError::Unavailable(msg),
    _ => ApiError::Malformed(msg),
  }
}

/// Client for Botge's bearer-only `/app/v1` companion API (excluding Guess and compose).
#[derive(Clone, Debug)]
pub struct BotgeClient {
  /// Normalized base URL without a trailing slash.
  base_url: String,
  /// Shared bounded HTTP client.
  http: Client,
}

impl BotgeClient {
  /// Creates a client targeting `base_url` (for example `https://botge.example.com`).
  ///
  /// # Errors
  ///
  /// Returns [`ApiError::Network`] if the HTTP client cannot be built.
  pub fn new(base_url: impl Into<String>) -> Result<Self, ApiError> {
    let mut normalized = base_url.into();
    while normalized.ends_with('/') {
      normalized.pop();
    }
    Ok(Self {
      base_url: normalized,
      http: build_http_client()?,
    })
  }

  /// Returns the normalized base URL.
  #[must_use]
  pub fn base_url(&self) -> &str {
    &self.base_url
  }

  /// Sends an authenticated JSON `POST` to `/app/v1{path}` and deserializes the response.
  ///
  /// # Errors
  ///
  /// Returns [`ApiError`] for HTTP errors, OAuth expiry, network issues, or malformed JSON.
  async fn post_json<Req: Serialize + Sync, Res: DeserializeOwned>(
    &self,
    token: &str,
    path: &str,
    payload: Option<&Req>,
  ) -> Result<Res, ApiError> {
    let url = format!("{}/app/v1{path}", self.base_url);
    let mut request = self
      .http
      .post(url)
      .header(header::AUTHORIZATION, format!("Bearer {token}"))
      .header(header::ACCEPT, "application/json");
    if let Some(body) = payload {
      request = request.json(body);
    }
    let mut response = request
      .send()
      .await
      .map_err(|err| ApiError::Network(format!("Could not reach Botge: {err}")))?;
    let status = response.status();
    let bytes = read_bounded(&mut response, MAX_API_BYTES).await?;
    if !status.is_success() {
      return Err(map_status_error(status, &bytes));
    }
    serde_json::from_slice(&bytes)
      .map_err(|err| ApiError::Malformed(format!("Malformed Botge response: {err}")))
  }

  /// Lists Discord servers shared with Botge (`POST /app/v1/guilds`).
  ///
  /// # Errors
  ///
  /// Returns [`ApiError`] on transport, auth, or decoding failures.
  pub async fn list_guilds(&self, token: &str) -> Result<GuildsResponse, ApiError> {
    self.post_json::<(), _>(token, "/guilds", None).await
  }

  /// Loads a guild's emote catalog and caller capabilities (`POST /app/v1/catalog`).
  ///
  /// # Errors
  ///
  /// Returns [`ApiError`] on transport, auth, permission, or decoding failures.
  pub async fn read_catalog(&self, token: &str, guild_id: &str) -> Result<CatalogPage, ApiError> {
    let req = GuildRequest {
      guild_id: guild_id.to_owned(),
    };
    self.post_json(token, "/catalog", Some(&req)).await
  }

  /// Adds one 7TV emote to a guild (`POST /app/v1/emotes`).
  ///
  /// # Errors
  ///
  /// Returns [`ApiError`] on conflict, permission denial, auth, or transport failures.
  pub async fn add_emote(
    &self,
    token: &str,
    guild_id: &str,
    emote_id: &str,
  ) -> Result<AddEmoteResponse, ApiError> {
    let req = ChangeEmoteRequest {
      guild_id: guild_id.to_owned(),
      emote_id: emote_id.to_owned(),
    };
    self.post_json(token, "/emotes", Some(&req)).await
  }

  /// Removes one individual guild emote addition (`POST /app/v1/emotes/remove`).
  ///
  /// # Errors
  ///
  /// Returns [`ApiError`] on missing emote, permission denial, auth, or transport failures.
  pub async fn remove_emote(
    &self,
    token: &str,
    guild_id: &str,
    emote_id: &str,
  ) -> Result<RemoveEmoteResponse, ApiError> {
    let req = ChangeEmoteRequest {
      guild_id: guild_id.to_owned(),
      emote_id: emote_id.to_owned(),
    };
    self.post_json(token, "/emotes/remove", Some(&req)).await
  }

  /// Applies one mutation to 1..=12 distinct emotes (`POST /app/v1/emotes/batch`).
  ///
  /// # Errors
  ///
  /// Returns [`ApiError::InvalidInput`] if `emote_ids` is empty or exceeds [`MAX_BATCH_EMOTES`].
  pub async fn change_emotes(
    &self,
    token: &str,
    guild_id: &str,
    action: EmoteAction,
    emote_ids: Vec<String>,
  ) -> Result<Vec<EmoteChange>, ApiError> {
    if emote_ids.is_empty() || emote_ids.len() > MAX_BATCH_EMOTES {
      return Err(ApiError::InvalidInput(format!(
        "Select between 1 and {MAX_BATCH_EMOTES} emotes."
      )));
    }
    let req = ChangeEmotesRequest {
      guild_id: guild_id.to_owned(),
      action,
      emote_ids,
    };
    self.post_json(token, "/emotes/batch", Some(&req)).await
  }

  /// Reads guild voice settings and joinable channels (`POST /app/v1/settings`).
  ///
  /// # Errors
  ///
  /// Returns [`ApiError`] on transport, auth, permission, or decoding failures.
  pub async fn read_voice_settings(
    &self,
    token: &str,
    guild_id: &str,
  ) -> Result<VoiceSettingsResponse, ApiError> {
    let req = GuildRequest {
      guild_id: guild_id.to_owned(),
    };
    self.post_json(token, "/settings", Some(&req)).await
  }

  /// Saves guild voice settings (`POST /app/v1/settings/voice`).
  ///
  /// # Errors
  ///
  /// Returns [`ApiError`] on transport, auth, permission, or validation failures.
  pub async fn save_voice_settings(
    &self,
    token: &str,
    guild_id: &str,
    voice: VoiceSettings,
  ) -> Result<VoiceSettingsResponse, ApiError> {
    let req = SaveVoiceSettingsRequest {
      guild_id: guild_id.to_owned(),
      voice,
    };
    self.post_json(token, "/settings/voice", Some(&req)).await
  }

  /// Reads guild emote policy and live roles (`POST /app/v1/settings/emotes/read`).
  ///
  /// # Errors
  ///
  /// Returns [`ApiError`] on transport, auth, permission, or decoding failures.
  pub async fn read_emote_settings(
    &self,
    token: &str,
    guild_id: &str,
  ) -> Result<EmoteSettingsResponse, ApiError> {
    let req = GuildRequest {
      guild_id: guild_id.to_owned(),
    };
    self
      .post_json(token, "/settings/emotes/read", Some(&req))
      .await
  }

  /// Saves guild emote policy (`POST /app/v1/settings/emotes`).
  ///
  /// # Errors
  ///
  /// Returns [`ApiError`] on transport, auth, permission, or validation failures.
  pub async fn save_emote_settings(
    &self,
    token: &str,
    guild_id: &str,
    emotes: GuildEmotesPayload,
  ) -> Result<EmoteSettingsResponse, ApiError> {
    let req = SaveEmoteSettingsRequest {
      guild_id: guild_id.to_owned(),
      emotes,
    };
    self.post_json(token, "/settings/emotes", Some(&req)).await
  }

  /// Reads the caller's personal border color (`POST /app/v1/settings/border/read`).
  ///
  /// # Errors
  ///
  /// Returns [`ApiError`] on transport, auth, or decoding failures.
  pub async fn read_border(&self, token: &str, guild_id: &str) -> Result<BorderResponse, ApiError> {
    let req = GuildRequest {
      guild_id: guild_id.to_owned(),
    };
    self
      .post_json(token, "/settings/border/read", Some(&req))
      .await
  }

  /// Saves or clears the caller's personal border color (`POST /app/v1/settings/border`).
  ///
  /// # Errors
  ///
  /// Returns [`ApiError`] on invalid hex color, auth, or transport failures.
  pub async fn save_border(
    &self,
    token: &str,
    guild_id: &str,
    color: &str,
  ) -> Result<BorderResponse, ApiError> {
    let req = SaveBorderRequest {
      guild_id: guild_id.to_owned(),
      color: color.to_owned(),
    };
    self.post_json(token, "/settings/border", Some(&req)).await
  }

  /// Lists saved catalog revisions for a guild (`POST /app/v1/catalog/history`).
  ///
  /// # Errors
  ///
  /// Returns [`ApiError`] on transport, auth, permission, or decoding failures.
  pub async fn list_history(
    &self,
    token: &str,
    guild_id: &str,
  ) -> Result<CatalogHistoryResponse, ApiError> {
    let req = GuildRequest {
      guild_id: guild_id.to_owned(),
    };
    self.post_json(token, "/catalog/history", Some(&req)).await
  }

  /// Previews restoring a catalog revision (`POST /app/v1/catalog/history/preview`).
  ///
  /// # Errors
  ///
  /// Returns [`ApiError`] on missing revision, auth, permission, or transport failures.
  pub async fn preview_restore(
    &self,
    token: &str,
    guild_id: &str,
    revision: u64,
  ) -> Result<CatalogPreview, ApiError> {
    let req = PreviewRevisionRequest {
      guild_id: guild_id.to_owned(),
      revision,
    };
    self
      .post_json(token, "/catalog/history/preview", Some(&req))
      .await
  }

  /// Restores a catalog revision after verifying `expected_revision` (`POST /app/v1/catalog/history/restore`).
  ///
  /// # Errors
  ///
  /// Returns [`ApiError`] on stale preview conflict, auth, permission, or transport failures.
  pub async fn restore_catalog(
    &self,
    token: &str,
    guild_id: &str,
    revision: u64,
    expected_revision: u64,
  ) -> Result<RestoredCatalogResponse, ApiError> {
    let req = ConfirmRestoreRequest {
      guild_id: guild_id.to_owned(),
      revision,
      expected_revision,
    };
    self
      .post_json(token, "/catalog/history/restore", Some(&req))
      .await
  }

  /// Issues a one-use ticket for `/app/v1/catalog/ws` (`POST /app/v1/catalog/watch`).
  ///
  /// # Errors
  ///
  /// Returns [`ApiError`] on transport, auth, membership, or conflict failures.
  pub async fn watch_ticket(&self, token: &str, guild_id: &str) -> Result<WatchTicket, ApiError> {
    let req = GuildRequest {
      guild_id: guild_id.to_owned(),
    };
    self.post_json(token, "/catalog/watch", Some(&req)).await
  }
}

/// Client for public 7TV v4 GraphQL discovery and bounded CDN image downloads.
#[derive(Clone, Debug)]
pub struct SevenTvClient {
  /// GraphQL endpoint URL.
  endpoint: Url,
  /// Shared bounded HTTP client.
  http: Client,
}

impl SevenTvClient {
  /// Creates a client targeting the production 7TV GraphQL endpoint.
  ///
  /// # Errors
  ///
  /// Returns [`ApiError`] if the URL or HTTP client fails to initialize.
  pub fn new() -> Result<Self, ApiError> {
    let endpoint = Url::parse(SEVENTV_GQL_ENDPOINT)
      .map_err(|err| ApiError::Malformed(format!("Invalid 7TV endpoint: {err}")))?;
    Self::with_endpoint(endpoint)
  }

  /// Creates a client targeting a custom endpoint (used in loopback tests).
  ///
  /// # Errors
  ///
  /// Returns [`ApiError::Network`] if the HTTP client fails to initialize.
  pub fn with_endpoint(endpoint: Url) -> Result<Self, ApiError> {
    Ok(Self {
      endpoint,
      http: build_http_client()?,
    })
  }

  /// Fetches one page of Trending or Top public 7TV emotes.
  ///
  /// # Errors
  ///
  /// Returns [`ApiError`] on transport, status, size, or parsing failures.
  pub async fn fetch_page(
    &self,
    mode: DiscoveryMode,
    page: u32,
    filter: &EmoteFilter,
  ) -> Result<DiscoveryPage, ApiError> {
    let body = build_discovery_request(mode, page, filter);
    let mut response = self
      .http
      .post(self.endpoint.clone())
      .header(header::ACCEPT, "application/json")
      .json(&body)
      .send()
      .await
      .map_err(|err| ApiError::Network(format!("Could not reach 7TV: {err}")))?;
    if !response.status().is_success() {
      return Err(ApiError::Unavailable(
        "7TV is unavailable. Try again shortly.".to_owned(),
      ));
    }
    let bytes = read_bounded(&mut response, MAX_API_BYTES).await?;
    let text = String::from_utf8(bytes)
      .map_err(|_err| ApiError::Malformed("7TV response was not valid UTF-8.".to_owned()))?;
    parse_seventv_page(&text).map_err(|msg| ApiError::Malformed(msg.to_owned()))
  }

  /// Downloads bounded image bytes from an allowlisted CDN URL.
  ///
  /// # Errors
  ///
  /// Returns [`ApiError`] on transport, non-2xx status, or oversized payloads.
  pub async fn download_media(&self, url: &Url) -> Result<Vec<u8>, ApiError> {
    let mut response = self
      .http
      .get(url.clone())
      .send()
      .await
      .map_err(|err| ApiError::Network(format!("Could not download emote media: {err}")))?;
    if !response.status().is_success() {
      return Err(ApiError::Unavailable(format!(
        "Emote media returned HTTP {}.",
        response.status()
      )));
    }
    read_bounded(&mut response, MAX_MEDIA_BYTES).await
  }
}

#[cfg(test)]
mod tests;
