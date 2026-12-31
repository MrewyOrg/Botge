//! `UniFFI` native bindings exposing `botge_client_core` to Swift, Kotlin, and C#.

#![expect(
  clippy::missing_const_for_fn,
  clippy::needless_pass_by_value,
  reason = "UniFFI scaffolding requires owned value parameters and non-const exported functions"
)]

pub mod bridge;

#[cfg(test)]
mod tests;

use std::fmt;

use botge_client_core::{
  catalog_sync::{
    BatchSummary as CoreBatchSummary, WatchEffect as CoreWatchEffect,
    WatchEventInput as CoreWatchEventInput, WatchStatus as CoreWatchStatus,
    WatchTransition as CoreWatchTransition,
  },
  discovery::{
    CatalogParseMode as CoreCatalogParseMode, CdnOrigin as CoreCdnOrigin,
    DiscoveryEmote as CoreDiscoveryEmote, DiscoveryMode as CoreDiscoveryMode,
    DiscoveryPage as CoreDiscoveryPage, EmoteFilter as CoreEmoteFilter,
    MotionFilter as CoreMotionFilter, OverlayFilter as CoreOverlayFilter,
  },
  guess::{GuessEffect as CoreGuessEffect, MatchResult as CoreMatchResult},
  oauth::{
    ActivityAccessToken as CoreActivityAccessToken, EnsureTokenOutcome as CoreEnsureTokenOutcome,
    OAuthTokens as CoreOAuthTokens,
  },
  validation::{
    CdnUrlPolicy as CoreCdnUrlPolicy, NormalizedUrl as CoreNormalizedUrl,
    ServerUrlPolicy as CoreServerUrlPolicy,
  },
  wire::{
    AddEmoteResponse as CoreAddEmoteResponse, ApiError as CoreApiError,
    ApiErrorKind as CoreApiErrorKind, BorderResponse as CoreBorderResponse,
    CatalogEdit as CoreCatalogEdit, CatalogEmote as CoreCatalogEmote,
    CatalogHistoryResponse as CoreCatalogHistoryResponse, CatalogPage as CoreCatalogPage,
    CatalogPreview as CoreCatalogPreview, CatalogRevision as CoreCatalogRevision,
    ChangeEmoteRequest as CoreChangeEmoteRequest, ChangeEmotesRequest as CoreChangeEmotesRequest,
    ConfirmRestoreRequest as CoreConfirmRestoreRequest, EmoteAction as CoreEmoteAction,
    EmoteChange as CoreEmoteChange, EmoteSettingsResponse as CoreEmoteSettingsResponse,
    GameCommand as CoreGameCommand, GameMessage as CoreGameMessage, GamePhase as CoreGamePhase,
    GameScore as CoreGameScore, GameSnapshot as CoreGameSnapshot, GameTicket as CoreGameTicket,
    GuildEmotesPayload as CoreGuildEmotesPayload, GuildRequest as CoreGuildRequest,
    GuildRole as CoreGuildRole, GuildsResponse as CoreGuildsResponse,
    JoinGameRequest as CoreJoinGameRequest, PreviewRevisionRequest as CorePreviewRevisionRequest,
    RemoveEmoteResponse as CoreRemoveEmoteResponse,
    RestoredCatalogResponse as CoreRestoredCatalogResponse,
    SaveBorderRequest as CoreSaveBorderRequest,
    SaveEmoteSettingsRequest as CoreSaveEmoteSettingsRequest,
    SaveVoiceSettingsRequest as CoreSaveVoiceSettingsRequest, SharedGuess as CoreSharedGuess,
    SharedGuild as CoreSharedGuild, VoiceChannel as CoreVoiceChannel,
    VoiceSettings as CoreVoiceSettings, VoiceSettingsResponse as CoreVoiceSettingsResponse,
    WatchCommand as CoreWatchCommand, WatchEvent as CoreWatchEvent, WatchTicket as CoreWatchTicket,
  },
};
use bridge::{
  AuthSessionBridge, BridgeError, BridgeOAuthCallbackErrorKind, BridgeTokenErrorKind,
  CatalogSyncBridge, DiscoveryCacheBridge, GuessStateBridge,
  ParsedEmoteChanges as BridgeParsedChanges, RoomCodeParts,
  ServerCatalogOutcome as BridgeServerCatalogOutcome, WatchReducerBridge,
};

uniffi::setup_scaffolding!();

// ---------------------------------------------------------------------------
// Error & Policy Enums
// ---------------------------------------------------------------------------

/// Normalized error category shared across Botge companion clients.
#[derive(Clone, Copy, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum ApiErrorKind {
  /// Bearer token expired or was rejected (`code == "oauth_expired"` or HTTP 401).
  OAuthExpired,
  /// Request validation failed (HTTP 400).
  InvalidInput,
  /// Caller lacks permission for the operation (HTTP 403).
  Forbidden,
  /// Resource was not found (HTTP 404).
  NotFound,
  /// Conflict with existing guild state or concurrent edit (HTTP 409).
  Conflict,
  /// Rate or concurrency limit reached (HTTP 429).
  RateLimited,
  /// Server or upstream is temporarily unavailable (HTTP 5xx).
  Unavailable,
  /// Network, timeout, or redirect failure.
  Network,
  /// Malformed, oversized, or non-JSON response payload.
  Malformed,
}

impl From<CoreApiErrorKind> for ApiErrorKind {
  fn from(kind: CoreApiErrorKind) -> Self {
    match kind {
      CoreApiErrorKind::OAuthExpired => Self::OAuthExpired,
      CoreApiErrorKind::InvalidInput => Self::InvalidInput,
      CoreApiErrorKind::Forbidden => Self::Forbidden,
      CoreApiErrorKind::NotFound => Self::NotFound,
      CoreApiErrorKind::Conflict => Self::Conflict,
      CoreApiErrorKind::RateLimited => Self::RateLimited,
      CoreApiErrorKind::Unavailable => Self::Unavailable,
      CoreApiErrorKind::Network => Self::Network,
      CoreApiErrorKind::Malformed => Self::Malformed,
    }
  }
}

/// Failure category returned when decoding a Discord OAuth token endpoint response.
#[derive(Clone, Copy, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum TokenErrorKind {
  /// Discord rejected the credentials (`invalid_grant`, HTTP 400/401, or other 4xx).
  Rejected,
  /// Discord rate-limited the request (HTTP 429).
  RateLimited,
  /// Discord OAuth service returned a 5xx server error.
  Unavailable,
  /// Response payload was malformed or omitted required fields.
  Malformed,
}

impl From<BridgeTokenErrorKind> for TokenErrorKind {
  fn from(kind: BridgeTokenErrorKind) -> Self {
    match kind {
      BridgeTokenErrorKind::Rejected => Self::Rejected,
      BridgeTokenErrorKind::RateLimited => Self::RateLimited,
      BridgeTokenErrorKind::Unavailable => Self::Unavailable,
      BridgeTokenErrorKind::Malformed => Self::Malformed,
    }
  }
}

/// Failure category returned when validating an OAuth authorization callback URL.
#[derive(Clone, Copy, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum OAuthCallbackErrorKind {
  /// Redirect URL could not be parsed or mismatched the expected redirect target.
  InvalidUrl,
  /// User or provider denied authorization (`?error=...`).
  Denied,
  /// Callback `state` parameter was missing or did not match the expected state.
  StateMismatch,
  /// Callback omitted `code` or returned an empty/oversized code.
  MissingCode,
}

impl From<BridgeOAuthCallbackErrorKind> for OAuthCallbackErrorKind {
  fn from(kind: BridgeOAuthCallbackErrorKind) -> Self {
    match kind {
      BridgeOAuthCallbackErrorKind::InvalidUrl => Self::InvalidUrl,
      BridgeOAuthCallbackErrorKind::Denied => Self::Denied,
      BridgeOAuthCallbackErrorKind::StateMismatch => Self::StateMismatch,
      BridgeOAuthCallbackErrorKind::MissingCode => Self::MissingCode,
    }
  }
}

/// Error returned across the `UniFFI` boundary by fallible client core operations.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Error)]
pub enum BotgeCoreError {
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
    kind: TokenErrorKind,
    /// User-facing error message.
    detail: String,
  },
  /// OAuth callback validation error.
  OAuthCallback {
    /// Callback error kind.
    kind: OAuthCallbackErrorKind,
    /// User-facing error message.
    detail: String,
  },
}

impl fmt::Display for BotgeCoreError {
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

impl std::error::Error for BotgeCoreError {}

impl From<BridgeError> for BotgeCoreError {
  fn from(err: BridgeError) -> Self {
    match err {
      BridgeError::Validation { detail } => Self::Validation { detail },
      BridgeError::Malformed { detail } => Self::Malformed { detail },
      BridgeError::Api { kind, detail } => Self::Api {
        kind: kind.into(),
        detail,
      },
      BridgeError::Token { kind, detail } => Self::Token {
        kind: kind.into(),
        detail,
      },
      BridgeError::OAuthCallback { kind, detail } => Self::OAuthCallback {
        kind: kind.into(),
        detail,
      },
    }
  }
}

/// Policy controlling how Botge server base URLs are normalized and restricted.
#[derive(Clone, Copy, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum ServerUrlPolicy {
  /// Requires an explicit scheme (`https://` or `http://` on `127.0.0.1`, `localhost`, `::1`, `[::1]`).
  Strict,
  /// Auto-prepends `https://` for scheme-less dotted hosts, strips `/app/v1`, and restricts
  /// loopback `http://` strictly to `127.0.0.1` and `localhost`.
  ExtensionUserInput,
}

impl From<ServerUrlPolicy> for CoreServerUrlPolicy {
  fn from(policy: ServerUrlPolicy) -> Self {
    match policy {
      ServerUrlPolicy::Strict => Self::Strict,
      ServerUrlPolicy::ExtensionUserInput => Self::ExtensionUserInput,
    }
  }
}

/// Policy controlling how `/7tv-cdn/...` paths are resolved to `https://cdn.7tv.app/...` URLs.
#[derive(Clone, Copy, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum CdnUrlPolicy {
  /// Keeps the path and extension as provided.
  PreserveExtension,
  /// Rejects `.avif` and rewrites the file stem to `.gif` (animated) or `.png` (static).
  ForceGifOrPng,
}

impl From<CdnUrlPolicy> for CoreCdnUrlPolicy {
  fn from(policy: CdnUrlPolicy) -> Self {
    match policy {
      CdnUrlPolicy::PreserveExtension => Self::PreserveExtension,
      CdnUrlPolicy::ForceGifOrPng => Self::ForceGifOrPng,
    }
  }
}

// ---------------------------------------------------------------------------
// Wire & Validation Records / Enums
// ---------------------------------------------------------------------------

/// Typed `/app/v1` and 7TV API error record.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct ApiErrorInfo {
  /// Categorized error kind.
  pub kind: ApiErrorKind,
  /// Concise user-facing error message.
  pub message: String,
}

impl From<CoreApiError> for ApiErrorInfo {
  fn from(err: CoreApiError) -> Self {
    Self {
      kind: err.kind.into(),
      message: err.message,
    }
  }
}

/// Normalized Botge server base URL and matching origin permission pattern.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct NormalizedUrl {
  /// Normalized base URL without a trailing slash.
  pub base_url: String,
  /// Chrome extension host permission pattern for the normalized origin.
  pub origin_pattern: String,
}

impl From<CoreNormalizedUrl> for NormalizedUrl {
  fn from(url: CoreNormalizedUrl) -> Self {
    Self {
      base_url: url.base_url,
      origin_pattern: url.origin_pattern,
    }
  }
}

/// Validated Guess room code and server-side instance ID.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct RoomCodeInfo {
  /// Normalized uppercase room code without `app-`.
  pub code: String,
  /// Server-side instance ID (`app-{code}`).
  pub instance_id: String,
}

impl From<RoomCodeParts> for RoomCodeInfo {
  fn from(parts: RoomCodeParts) -> Self {
    Self {
      code: parts.code,
      instance_id: parts.instance_id,
    }
  }
}

/// Request body carrying only a guild ID.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct GuildRequest {
  /// Target Discord guild ID.
  pub guild_id: String,
}

impl From<GuildRequest> for CoreGuildRequest {
  fn from(req: GuildRequest) -> Self {
    Self {
      guild_id: req.guild_id,
    }
  }
}

/// One shared Discord server returned by `POST /app/v1/guilds`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct SharedGuild {
  /// Discord guild snowflake ID.
  pub id: String,
  /// Guild display name.
  pub name: String,
  /// Optional CDN icon URL.
  pub icon: Option<String>,
  /// Whether the caller has administrator permissions in this guild.
  pub administrator: bool,
}

impl From<CoreSharedGuild> for SharedGuild {
  fn from(g: CoreSharedGuild) -> Self {
    Self {
      id: g.id,
      name: g.name,
      icon: g.icon,
      administrator: g.administrator,
    }
  }
}

/// Response from `POST /app/v1/guilds`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct GuildsResponse {
  /// Servers shared between the authenticated user and Botge.
  pub guilds: Vec<SharedGuild>,
}

impl From<CoreGuildsResponse> for GuildsResponse {
  fn from(resp: CoreGuildsResponse) -> Self {
    Self {
      guilds: resp.guilds.into_iter().map(Into::into).collect(),
    }
  }
}

/// One emote entry returned by `/app/v1/catalog`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct CatalogEmote {
  /// Provider display name.
  pub name: String,
  /// Provider label (for example `7TV`).
  pub source: String,
  /// Relative `/7tv-cdn/...` path for tile rendering.
  pub image: String,
  /// Optional higher-resolution preview path.
  pub preview: Option<String>,
  /// Whether the emote is animated.
  pub animated: bool,
  /// Whether the emote is a zero-width overlay emote.
  pub overlaying: bool,
  /// Provider tags attached to the emote.
  pub tags: Vec<String>,
  /// Whether this entry is an individual guild addition (removable).
  pub added: bool,
  /// Canonical 7TV emote identifier.
  pub seven_tv_id: Option<String>,
  /// Optional compose token for `/emote-compose`.
  pub compose_token: Option<String>,
}

impl From<CoreCatalogEmote> for CatalogEmote {
  fn from(e: CoreCatalogEmote) -> Self {
    Self {
      name: e.name,
      source: e.source,
      image: e.image,
      preview: e.preview,
      animated: e.animated,
      overlaying: e.overlaying,
      tags: e.tags,
      added: e.added,
      seven_tv_id: e.seven_tv_id,
      compose_token: e.compose_token,
    }
  }
}

impl From<CatalogEmote> for CoreCatalogEmote {
  fn from(e: CatalogEmote) -> Self {
    Self {
      name: e.name,
      source: e.source,
      image: e.image,
      preview: e.preview,
      animated: e.animated,
      overlaying: e.overlaying,
      tags: e.tags,
      added: e.added,
      seven_tv_id: e.seven_tv_id,
      compose_token: e.compose_token,
    }
  }
}

/// Response from `POST /app/v1/catalog`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct CatalogPage {
  /// Status message returned by the API.
  pub message: String,
  /// Combined guild feed and individual emote entries.
  pub emotes: Vec<CatalogEmote>,
  /// Whether the caller may add or remove guild emotes.
  pub can_manage_emotes: bool,
  /// Whether the caller may compose discovery emotes.
  pub can_compose_discovery: bool,
}

impl From<CoreCatalogPage> for CatalogPage {
  fn from(page: CoreCatalogPage) -> Self {
    Self {
      message: page.message,
      emotes: page.emotes.into_iter().map(Into::into).collect(),
      can_manage_emotes: page.can_manage_emotes,
      can_compose_discovery: page.can_compose_discovery,
    }
  }
}

impl From<CatalogPage> for CoreCatalogPage {
  fn from(page: CatalogPage) -> Self {
    Self {
      message: page.message,
      emotes: page.emotes.into_iter().map(Into::into).collect(),
      can_manage_emotes: page.can_manage_emotes,
      can_compose_discovery: page.can_compose_discovery,
    }
  }
}

/// Request body for `POST /app/v1/emotes` and `POST /app/v1/emotes/remove`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct ChangeEmoteRequest {
  /// Target guild ID.
  pub guild_id: String,
  /// 7TV emote ID to add or remove.
  pub emote_id: String,
}

impl From<ChangeEmoteRequest> for CoreChangeEmoteRequest {
  fn from(req: ChangeEmoteRequest) -> Self {
    Self {
      guild_id: req.guild_id,
      emote_id: req.emote_id,
    }
  }
}

/// Response from `POST /app/v1/emotes`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct AddEmoteResponse {
  /// Confirmation message.
  pub message: String,
  /// Whether the emote was added.
  pub added: bool,
}

impl From<CoreAddEmoteResponse> for AddEmoteResponse {
  fn from(resp: CoreAddEmoteResponse) -> Self {
    Self {
      message: resp.message,
      added: resp.added,
    }
  }
}

/// Response from `POST /app/v1/emotes/remove`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct RemoveEmoteResponse {
  /// Confirmation message.
  pub message: String,
  /// Whether the emote was removed.
  pub removed: bool,
}

impl From<CoreRemoveEmoteResponse> for RemoveEmoteResponse {
  fn from(resp: CoreRemoveEmoteResponse) -> Self {
    Self {
      message: resp.message,
      removed: resp.removed,
    }
  }
}

/// Batch mutation action for `POST /app/v1/emotes/batch`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum EmoteAction {
  /// Add each specified emote to the guild.
  Add,
  /// Remove each specified emote from the guild.
  Remove,
}

impl From<EmoteAction> for CoreEmoteAction {
  fn from(action: EmoteAction) -> Self {
    match action {
      EmoteAction::Add => Self::Add,
      EmoteAction::Remove => Self::Remove,
    }
  }
}

/// Request body for `POST /app/v1/emotes/batch`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct ChangeEmotesRequest {
  /// Target guild ID.
  pub guild_id: String,
  /// Action to apply to every ID.
  pub action: EmoteAction,
  /// One to twelve distinct 7TV emote IDs.
  pub emote_ids: Vec<String>,
}

impl From<ChangeEmotesRequest> for CoreChangeEmotesRequest {
  fn from(req: ChangeEmotesRequest) -> Self {
    Self {
      guild_id: req.guild_id,
      action: req.action.into(),
      emote_ids: req.emote_ids,
    }
  }
}

/// Per-item outcome returned from `POST /app/v1/emotes/batch`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct EmoteChange {
  /// 7TV emote ID for this result.
  pub emote_id: String,
  /// Whether the operation succeeded.
  pub ok: bool,
  /// User-facing status or error message.
  pub message: String,
}

impl From<CoreEmoteChange> for EmoteChange {
  fn from(c: CoreEmoteChange) -> Self {
    Self {
      emote_id: c.emote_id,
      ok: c.ok,
      message: c.message,
    }
  }
}

impl From<EmoteChange> for CoreEmoteChange {
  fn from(c: EmoteChange) -> Self {
    Self {
      emote_id: c.emote_id,
      ok: c.ok,
      message: c.message,
    }
  }
}

/// Summary of parsed `/app/v1/emotes/batch` changes filtered by requested IDs.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct ParsedEmoteChanges {
  /// Distinct succeeded emote IDs matching the requested list.
  pub succeeded: Vec<String>,
  /// First error message reported by a failed entry, or empty if none.
  pub failure: String,
}

impl From<BridgeParsedChanges> for ParsedEmoteChanges {
  fn from(parsed: BridgeParsedChanges) -> Self {
    Self {
      succeeded: parsed.succeeded,
      failure: parsed.failure,
    }
  }
}

/// Voice settings persisted per guild.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct VoiceSettings {
  /// Selected Discord voice channel ID, or `None` when cleared.
  pub channel_id: Option<String>,
  /// Whether Botge updates the voice channel status.
  pub status_enabled: bool,
  /// Optional status emoji displayed while connected.
  pub status_emoji: Option<String>,
}

impl From<CoreVoiceSettings> for VoiceSettings {
  fn from(v: CoreVoiceSettings) -> Self {
    Self {
      channel_id: v.channel_id,
      status_enabled: v.status_enabled,
      status_emoji: v.status_emoji,
    }
  }
}

impl From<VoiceSettings> for CoreVoiceSettings {
  fn from(v: VoiceSettings) -> Self {
    Self {
      channel_id: v.channel_id,
      status_enabled: v.status_enabled,
      status_emoji: v.status_emoji,
    }
  }
}

/// Joinable Discord voice channel choice.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct VoiceChannel {
  /// Channel snowflake ID.
  pub id: String,
  /// Channel display name.
  pub name: String,
}

impl From<CoreVoiceChannel> for VoiceChannel {
  fn from(c: CoreVoiceChannel) -> Self {
    Self {
      id: c.id,
      name: c.name,
    }
  }
}

/// Response from `POST /app/v1/settings` and `POST /app/v1/settings/voice`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct VoiceSettingsResponse {
  /// Current saved voice settings.
  pub voice: VoiceSettings,
  /// Live voice channels Botge can join.
  pub channels: Vec<VoiceChannel>,
}

impl From<CoreVoiceSettingsResponse> for VoiceSettingsResponse {
  fn from(resp: CoreVoiceSettingsResponse) -> Self {
    Self {
      voice: resp.voice.into(),
      channels: resp.channels.into_iter().map(Into::into).collect(),
    }
  }
}

/// Request body for `POST /app/v1/settings/voice`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct SaveVoiceSettingsRequest {
  /// Target guild ID.
  pub guild_id: String,
  /// Replacement voice settings.
  pub voice: VoiceSettings,
}

impl From<SaveVoiceSettingsRequest> for CoreSaveVoiceSettingsRequest {
  fn from(req: SaveVoiceSettingsRequest) -> Self {
    Self {
      guild_id: req.guild_id,
      voice: req.voice.into(),
    }
  }
}

/// Guild role choice for emote manager permissions.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct GuildRole {
  /// Role snowflake ID.
  pub id: String,
  /// Role display name.
  pub name: String,
}

impl From<CoreGuildRole> for GuildRole {
  fn from(r: CoreGuildRole) -> Self {
    Self {
      id: r.id,
      name: r.name,
    }
  }
}

/// Guild emote policy settings without role picker choices.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct GuildEmotesPayload {
  /// Optional 7TV emote set ID feeding the guild catalog.
  pub seven_tv_set: Option<String>,
  /// Whether all guild members may manage individual additions.
  pub allow_everyone: bool,
  /// Role IDs permitted to manage additions when `allow_everyone` is false.
  pub allowed_roles: Vec<String>,
}

impl From<CoreGuildEmotesPayload> for GuildEmotesPayload {
  fn from(p: CoreGuildEmotesPayload) -> Self {
    Self {
      seven_tv_set: p.seven_tv_set,
      allow_everyone: p.allow_everyone,
      allowed_roles: p.allowed_roles,
    }
  }
}

impl From<GuildEmotesPayload> for CoreGuildEmotesPayload {
  fn from(p: GuildEmotesPayload) -> Self {
    Self {
      seven_tv_set: p.seven_tv_set,
      allow_everyone: p.allow_everyone,
      allowed_roles: p.allowed_roles,
    }
  }
}

/// Response from `POST /app/v1/settings/emotes/read` and `POST /app/v1/settings/emotes`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct EmoteSettingsResponse {
  /// Optional 7TV emote set ID feeding the guild catalog.
  pub seven_tv_set: Option<String>,
  /// Whether all guild members may manage individual additions.
  pub allow_everyone: bool,
  /// Role IDs permitted to manage additions when `allow_everyone` is false.
  pub allowed_roles: Vec<String>,
  /// Live guild roles available for selection.
  pub roles: Vec<GuildRole>,
}

impl From<CoreEmoteSettingsResponse> for EmoteSettingsResponse {
  fn from(resp: CoreEmoteSettingsResponse) -> Self {
    Self {
      seven_tv_set: resp.seven_tv_set,
      allow_everyone: resp.allow_everyone,
      allowed_roles: resp.allowed_roles,
      roles: resp.roles.into_iter().map(Into::into).collect(),
    }
  }
}

/// Request body for `POST /app/v1/settings/emotes`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct SaveEmoteSettingsRequest {
  /// Target guild ID.
  pub guild_id: String,
  /// Replacement emote policy.
  pub emotes: GuildEmotesPayload,
}

impl From<SaveEmoteSettingsRequest> for CoreSaveEmoteSettingsRequest {
  fn from(req: SaveEmoteSettingsRequest) -> Self {
    Self {
      guild_id: req.guild_id,
      emotes: req.emotes.into(),
    }
  }
}

/// Response from `POST /app/v1/settings/border/read` and `POST /app/v1/settings/border`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct BorderResponse {
  /// Six-digit uppercase RGB hex string without `#`, or empty when cleared.
  pub color: String,
}

impl From<CoreBorderResponse> for BorderResponse {
  fn from(resp: CoreBorderResponse) -> Self {
    Self { color: resp.color }
  }
}

/// Request body for `POST /app/v1/settings/border`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct SaveBorderRequest {
  /// Guild context ID (border preference itself belongs to the user).
  pub guild_id: String,
  /// Six-digit hex color (optional `#`), or empty string to clear.
  pub color: String,
}

impl From<SaveBorderRequest> for CoreSaveBorderRequest {
  fn from(req: SaveBorderRequest) -> Self {
    Self {
      guild_id: req.guild_id,
      color: req.color,
    }
  }
}

/// Action recorded for one catalog revision.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum CatalogEdit {
  /// Initial snapshot recorded before revision history began.
  Baseline,
  /// An emote was added.
  Added {
    /// Added 7TV emote ID.
    emote_id: String,
    /// Emote name at the time of addition.
    name: String,
  },
  /// An emote was removed.
  Removed {
    /// Removed 7TV emote ID.
    emote_id: String,
    /// Emote name before removal.
    name: String,
  },
  /// Emote settings policy changed.
  Settings,
  /// An earlier revision was restored.
  Restored {
    /// Source revision number.
    revision: u64,
  },
  /// Unrecognized future edit type from a newer server version.
  Unknown,
}

impl From<CoreCatalogEdit> for CatalogEdit {
  fn from(edit: CoreCatalogEdit) -> Self {
    match edit {
      CoreCatalogEdit::Baseline => Self::Baseline,
      CoreCatalogEdit::Added { emote_id, name } => Self::Added { emote_id, name },
      CoreCatalogEdit::Removed { emote_id, name } => Self::Removed { emote_id, name },
      CoreCatalogEdit::Settings => Self::Settings,
      CoreCatalogEdit::Restored { revision } => Self::Restored { revision },
      CoreCatalogEdit::Unknown => Self::Unknown,
    }
  }
}

/// Metadata entry for one saved catalog revision.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct CatalogRevision {
  /// Guild-scoped revision number.
  pub revision: u64,
  /// Unix timestamp in seconds when recorded.
  pub recorded_at: u64,
  /// Actor Discord ID, or `None` for baseline/system edits.
  pub actor_id: Option<String>,
  /// Edit summary for this revision.
  pub edit: CatalogEdit,
}

impl From<CoreCatalogRevision> for CatalogRevision {
  fn from(rev: CoreCatalogRevision) -> Self {
    Self {
      revision: rev.revision,
      recorded_at: rev.recorded_at,
      actor_id: rev.actor_id,
      edit: rev.edit.into(),
    }
  }
}

/// Response from `POST /app/v1/catalog/history`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct CatalogHistoryResponse {
  /// Current revision number used as `expected_revision` on restore.
  pub current_revision: u64,
  /// Saved revisions, newest first.
  pub revisions: Vec<CatalogRevision>,
}

impl From<CoreCatalogHistoryResponse> for CatalogHistoryResponse {
  fn from(resp: CoreCatalogHistoryResponse) -> Self {
    Self {
      current_revision: resp.current_revision,
      revisions: resp.revisions.into_iter().map(Into::into).collect(),
    }
  }
}

/// Request body for `POST /app/v1/catalog/history/preview`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct PreviewRevisionRequest {
  /// Target guild ID.
  pub guild_id: String,
  /// Revision number to preview.
  pub revision: u64,
}

impl From<PreviewRevisionRequest> for CorePreviewRevisionRequest {
  fn from(req: PreviewRevisionRequest) -> Self {
    Self {
      guild_id: req.guild_id,
      revision: req.revision,
    }
  }
}

/// Response from `POST /app/v1/catalog/history/preview`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct CatalogPreview {
  /// Revision currently active in the guild.
  pub current_revision: u64,
  /// Revision that would be restored.
  pub target_revision: u64,
  /// Emote names that would be added.
  pub added: Vec<String>,
  /// Emote names that would be removed.
  pub removed: Vec<String>,
  /// Emote names whose metadata would change.
  pub updated: Vec<String>,
  /// Whether the catalog order would change.
  pub order_changed: bool,
  /// Active emote policy before restore.
  pub current_settings: GuildEmotesPayload,
  /// Emote policy after restore.
  pub restored_settings: GuildEmotesPayload,
}

impl From<CoreCatalogPreview> for CatalogPreview {
  fn from(p: CoreCatalogPreview) -> Self {
    Self {
      current_revision: p.current_revision,
      target_revision: p.target_revision,
      added: p.added,
      removed: p.removed,
      updated: p.updated,
      order_changed: p.order_changed,
      current_settings: p.current_settings.into(),
      restored_settings: p.restored_settings.into(),
    }
  }
}

/// Request body for `POST /app/v1/catalog/history/restore`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct ConfirmRestoreRequest {
  /// Target guild ID.
  pub guild_id: String,
  /// Revision number to restore.
  pub revision: u64,
  /// Current revision observed during preview.
  pub expected_revision: u64,
}

impl From<ConfirmRestoreRequest> for CoreConfirmRestoreRequest {
  fn from(req: ConfirmRestoreRequest) -> Self {
    Self {
      guild_id: req.guild_id,
      revision: req.revision,
      expected_revision: req.expected_revision,
    }
  }
}

/// Response from `POST /app/v1/catalog/history/restore`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct RestoredCatalogResponse {
  /// New current revision number after restore commits.
  pub current_revision: u64,
}

impl From<CoreRestoredCatalogResponse> for RestoredCatalogResponse {
  fn from(resp: CoreRestoredCatalogResponse) -> Self {
    Self {
      current_revision: resp.current_revision,
    }
  }
}

/// Response from `POST /app/v1/catalog/watch`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct WatchTicket {
  /// One-use ticket presented over `/app/v1/catalog/ws`.
  pub ticket: String,
}

impl From<CoreWatchTicket> for WatchTicket {
  fn from(t: CoreWatchTicket) -> Self {
    Self { ticket: t.ticket }
  }
}

/// First message sent over `/app/v1/catalog/ws`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum WatchCommand {
  /// Redeems a watch ticket.
  Watch {
    /// One-use ticket from `/app/v1/catalog/watch`.
    ticket: String,
  },
}

impl From<WatchCommand> for CoreWatchCommand {
  fn from(cmd: WatchCommand) -> Self {
    match cmd {
      WatchCommand::Watch { ticket } => Self::Watch { ticket },
    }
  }
}

/// Messages received from `/app/v1/catalog/ws`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum WatchEvent {
  /// Subscription accepted.
  Watching,
  /// Guild catalog may have changed; reload via HTTP.
  Changed,
  /// Server rejected or terminated the watch stream.
  Error {
    /// Human-readable error message.
    message: String,
  },
}

impl From<CoreWatchEvent> for WatchEvent {
  fn from(ev: CoreWatchEvent) -> Self {
    match ev {
      CoreWatchEvent::Watching => Self::Watching,
      CoreWatchEvent::Changed => Self::Changed,
      CoreWatchEvent::Error { message } => Self::Error { message },
    }
  }
}

impl From<WatchEvent> for CoreWatchEvent {
  fn from(ev: WatchEvent) -> Self {
    match ev {
      WatchEvent::Watching => Self::Watching,
      WatchEvent::Changed => Self::Changed,
      WatchEvent::Error { message } => Self::Error { message },
    }
  }
}

/// Request body for `POST /app/v1/game/join`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct JoinGameRequest {
  /// Target guild ID.
  pub guild_id: String,
  /// Room instance ID (`app-{code}` for apps or Activity instance ID).
  pub instance_id: String,
}

impl From<JoinGameRequest> for CoreJoinGameRequest {
  fn from(req: JoinGameRequest) -> Self {
    Self {
      guild_id: req.guild_id,
      instance_id: req.instance_id,
    }
  }
}

/// Response from `POST /app/v1/game/join`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct GameTicket {
  /// One-use ticket presented over `/app/v1/game/ws`.
  pub ticket: String,
  /// Signed-in user's Discord account ID.
  pub user_id: String,
}

impl From<CoreGameTicket> for GameTicket {
  fn from(t: CoreGameTicket) -> Self {
    Self {
      ticket: t.ticket,
      user_id: t.user_id,
    }
  }
}

/// Phase of a multiplayer Guess match.
#[derive(Clone, Copy, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum GamePhase {
  /// Waiting for players to start.
  Lobby,
  /// Server is selecting emotes.
  Loading,
  /// Short pause before a round begins.
  Ready,
  /// Players are guessing.
  Round,
  /// Answer and round winner are revealed.
  Reveal,
  /// Match completed.
  Final,
}

impl From<CoreGamePhase> for GamePhase {
  fn from(phase: CoreGamePhase) -> Self {
    match phase {
      CoreGamePhase::Lobby => Self::Lobby,
      CoreGamePhase::Loading => Self::Loading,
      CoreGamePhase::Ready => Self::Ready,
      CoreGamePhase::Round => Self::Round,
      CoreGamePhase::Reveal => Self::Reveal,
      CoreGamePhase::Final => Self::Final,
    }
  }
}

impl From<GamePhase> for CoreGamePhase {
  fn from(phase: GamePhase) -> Self {
    match phase {
      GamePhase::Lobby => Self::Lobby,
      GamePhase::Loading => Self::Loading,
      GamePhase::Ready => Self::Ready,
      GamePhase::Round => Self::Round,
      GamePhase::Reveal => Self::Reveal,
      GamePhase::Final => Self::Final,
    }
  }
}

/// One player's scoreboard row in a Guess room.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct GameScore {
  /// Player Discord account ID.
  pub id: String,
  /// Current match score.
  pub score: u64,
}

impl From<CoreGameScore> for GameScore {
  fn from(s: CoreGameScore) -> Self {
    Self {
      id: s.id,
      score: s.score,
    }
  }
}

impl From<GameScore> for CoreGameScore {
  fn from(s: GameScore) -> Self {
    Self {
      id: s.id,
      score: s.score,
    }
  }
}

/// One recent wrong guess broadcast to the room.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct SharedGuess {
  /// Guessing player's Discord account ID.
  pub id: String,
  /// Guess text.
  pub text: String,
}

impl From<CoreSharedGuess> for SharedGuess {
  fn from(g: CoreSharedGuess) -> Self {
    Self {
      id: g.id,
      text: g.text,
    }
  }
}

impl From<SharedGuess> for CoreSharedGuess {
  fn from(g: SharedGuess) -> Self {
    Self {
      id: g.id,
      text: g.text,
    }
  }
}

/// Snapshot of a Guess room received in a `state` message.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct GameSnapshot {
  /// Current match phase.
  pub phase: GamePhase,
  /// Current 1-based round number (`0` in lobby).
  pub round: u64,
  /// Total rounds in this match (`0` in lobby).
  pub rounds: u64,
  /// Full round duration in milliseconds.
  pub round_ms: u64,
  /// Opaque token identifying the current round image.
  pub image: Option<String>,
  /// Milliseconds remaining in the current phase, clamped to non-negative values.
  pub remaining_ms: Option<u64>,
  /// Masked emote name with underscores for hidden letters during `Round`.
  pub hint: Option<String>,
  /// Revealed emote name during `Reveal`.
  pub answer: Option<String>,
  /// Winning player ID for the round during `Reveal`.
  pub winner: Option<String>,
  /// Points awarded to `winner` during `Reveal`.
  pub points: Option<u64>,
  /// Players sorted descending by score.
  pub players: Vec<GameScore>,
  /// Recent wrong guesses in the active round.
  pub guesses: Vec<SharedGuess>,
  /// Optional room notice (such as why a match could not start).
  pub notice: Option<String>,
}

impl From<CoreGameSnapshot> for GameSnapshot {
  fn from(s: CoreGameSnapshot) -> Self {
    Self {
      phase: s.phase.into(),
      round: s.round,
      rounds: s.rounds,
      round_ms: s.round_ms,
      image: s.image,
      remaining_ms: s.remaining_ms,
      hint: s.hint,
      answer: s.answer,
      winner: s.winner,
      points: s.points,
      players: s.players.into_iter().map(Into::into).collect(),
      guesses: s.guesses.into_iter().map(Into::into).collect(),
      notice: s.notice,
    }
  }
}

impl From<GameSnapshot> for CoreGameSnapshot {
  fn from(s: GameSnapshot) -> Self {
    Self {
      phase: s.phase.into(),
      round: s.round,
      rounds: s.rounds,
      round_ms: s.round_ms,
      image: s.image,
      remaining_ms: s.remaining_ms,
      hint: s.hint,
      answer: s.answer,
      winner: s.winner,
      points: s.points,
      players: s.players.into_iter().map(Into::into).collect(),
      guesses: s.guesses.into_iter().map(Into::into).collect(),
      notice: s.notice,
    }
  }
}

/// Client command sent over `/app/v1/game/ws`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum GameCommand {
  /// Redeems a join ticket.
  Join {
    /// One-use ticket from `/app/v1/game/join`.
    ticket: String,
  },
  /// Requests starting a match.
  Start,
  /// Submits a guess during a round.
  Guess {
    /// Guess text (at most 200 UTF-8 bytes).
    text: String,
  },
}

impl From<CoreGameCommand> for GameCommand {
  fn from(cmd: CoreGameCommand) -> Self {
    match cmd {
      CoreGameCommand::Join { ticket } => Self::Join { ticket },
      CoreGameCommand::Start => Self::Start,
      CoreGameCommand::Guess { text } => Self::Guess { text },
    }
  }
}

impl From<GameCommand> for CoreGameCommand {
  fn from(cmd: GameCommand) -> Self {
    match cmd {
      GameCommand::Join { ticket } => Self::Join { ticket },
      GameCommand::Start => Self::Start,
      GameCommand::Guess { text } => Self::Guess { text },
    }
  }
}

/// Server message received over `/app/v1/game/ws`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Enum)]
#[expect(
  clippy::large_enum_variant,
  reason = "UniFFI enum variants carry inline Record payloads"
)]
pub enum GameMessage {
  /// Updated room snapshot.
  State {
    /// Room snapshot.
    state: GameSnapshot,
  },
  /// Latest guess did not match the round's answer.
  Wrong,
  /// Room error before closing the connection.
  Error {
    /// User-facing reason.
    message: String,
  },
}

impl From<CoreGameMessage> for GameMessage {
  fn from(msg: CoreGameMessage) -> Self {
    match msg {
      CoreGameMessage::State { state } => Self::State {
        state: (*state).into(),
      },
      CoreGameMessage::Wrong => Self::Wrong,
      CoreGameMessage::Error { message } => Self::Error { message },
    }
  }
}

impl From<GameMessage> for CoreGameMessage {
  fn from(msg: GameMessage) -> Self {
    match msg {
      GameMessage::State { state } => Self::State {
        state: Box::new(state.into()),
      },
      GameMessage::Wrong => Self::Wrong,
      GameMessage::Error { message } => Self::Error { message },
    }
  }
}

// ---------------------------------------------------------------------------
// OAuth Records & Enums
// ---------------------------------------------------------------------------

/// Discord `OAuth2` token bundle.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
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

impl From<CoreOAuthTokens> for OAuthTokens {
  fn from(t: CoreOAuthTokens) -> Self {
    Self {
      access_token: t.access_token,
      refresh_token: t.refresh_token,
      expires_at: t.expires_at,
      scope: t.scope,
    }
  }
}

impl From<OAuthTokens> for CoreOAuthTokens {
  fn from(t: OAuthTokens) -> Self {
    Self {
      access_token: t.access_token,
      refresh_token: t.refresh_token,
      expires_at: t.expires_at,
      scope: t.scope,
    }
  }
}

/// Short-lived Activity access token.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct ActivityAccessToken {
  /// Bearer token returned by `/botge-api/auth`.
  pub value: String,
  /// Expiration timestamp in milliseconds (already reduced by the 30-second renewal margin).
  pub expires_at_ms: u64,
}

impl From<CoreActivityAccessToken> for ActivityAccessToken {
  fn from(t: CoreActivityAccessToken) -> Self {
    Self {
      value: t.value,
      expires_at_ms: t.expires_at_ms,
    }
  }
}

/// Key-value pair used for URL-encoded OAuth form requests.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct FormPair {
  /// Form field name.
  pub key: String,
  /// Form field value.
  pub value: String,
}

/// Result of checking or refreshing the active OAuth session token.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Enum)]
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
    waiters: u64,
  },
  /// No valid or refreshable tokens exist; user must sign in again.
  NeedsSignIn,
}

impl From<CoreEnsureTokenOutcome> for EnsureTokenOutcome {
  fn from(outcome: CoreEnsureTokenOutcome) -> Self {
    match outcome {
      CoreEnsureTokenOutcome::Ready { access_token } => Self::Ready { access_token },
      CoreEnsureTokenOutcome::StartRefresh {
        refresh_token,
        epoch,
      } => Self::StartRefresh {
        refresh_token,
        epoch,
      },
      CoreEnsureTokenOutcome::AwaitInFlightRefresh { epoch, waiters } => {
        Self::AwaitInFlightRefresh {
          epoch,
          waiters: u64::try_from(waiters).unwrap_or(u64::MAX),
        }
      }
      CoreEnsureTokenOutcome::NeedsSignIn => Self::NeedsSignIn,
    }
  }
}

// ---------------------------------------------------------------------------
// Discovery Records & Enums
// ---------------------------------------------------------------------------

/// Public 7TV ranking mode.
#[derive(Clone, Copy, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum DiscoveryMode {
  /// Weekly trending emotes.
  Trending,
  /// All-time top emotes.
  Top,
}

impl From<DiscoveryMode> for CoreDiscoveryMode {
  fn from(mode: DiscoveryMode) -> Self {
    match mode {
      DiscoveryMode::Trending => Self::Trending,
      DiscoveryMode::Top => Self::Top,
    }
  }
}

/// Motion filter for catalog and discovery views.
#[derive(Clone, Copy, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum MotionFilter {
  /// Show both animated and static emotes.
  Any,
  /// Show only animated emotes.
  Animated,
  /// Show only static emotes.
  Static,
}

impl From<MotionFilter> for CoreMotionFilter {
  fn from(filter: MotionFilter) -> Self {
    match filter {
      MotionFilter::Any => Self::Any,
      MotionFilter::Animated => Self::Animated,
      MotionFilter::Static => Self::Static,
    }
  }
}

/// Overlay (zero-width) filter for catalog and discovery views.
#[derive(Clone, Copy, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum OverlayFilter {
  /// Show both overlaying and base emotes.
  Any,
  /// Show only zero-width overlaying emotes.
  Overlaying,
  /// Show only standard base emotes.
  Regular,
}

impl From<OverlayFilter> for CoreOverlayFilter {
  fn from(filter: OverlayFilter) -> Self {
    match filter {
      OverlayFilter::Any => Self::Any,
      OverlayFilter::Overlaying => Self::Overlaying,
      OverlayFilter::Regular => Self::Regular,
    }
  }
}

/// Origin prefix applied to parsed 7TV discovery thumbnail paths.
#[derive(Clone, Copy, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum CdnOrigin {
  /// Rewrites URLs to `/7tv-cdn/...`.
  RelativeProxy,
  /// Keeps `https://cdn.7tv.app/...`.
  AbsoluteCdn,
}

impl From<CdnOrigin> for CoreCdnOrigin {
  fn from(origin: CdnOrigin) -> Self {
    match origin {
      CdnOrigin::RelativeProxy => Self::RelativeProxy,
      CdnOrigin::AbsoluteCdn => Self::AbsoluteCdn,
    }
  }
}

/// Validation mode for `parse_catalog_snapshot`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum CatalogParseMode {
  /// Validates bundled demo emotes.
  Demo,
  /// Validates server `/app/v1/catalog` snapshots.
  Server,
}

impl From<CatalogParseMode> for CoreCatalogParseMode {
  fn from(mode: CatalogParseMode) -> Self {
    match mode {
      CatalogParseMode::Demo => Self::Demo,
      CatalogParseMode::Server => Self::Server,
    }
  }
}

/// Search and filter settings applied to catalog tabs and 7TV discovery.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct EmoteFilter {
  /// Free-text search query.
  pub query: String,
  /// Comma-separated tag filter input.
  pub tags_input: String,
  /// Motion filter selection.
  pub motion: MotionFilter,
  /// Overlay filter selection.
  pub overlay: OverlayFilter,
  /// When true, matches only individually added guild emotes.
  pub added_only: bool,
  /// When true, tag terms also match synthetic labels.
  pub include_synthetic_tags: bool,
  /// Optional cap on comma-separated tag terms evaluated (`Some(12)` for Activity/native).
  pub max_tag_terms: Option<u32>,
}

impl From<EmoteFilter> for CoreEmoteFilter {
  fn from(filter: EmoteFilter) -> Self {
    Self {
      query: filter.query,
      tags_input: filter.tags_input,
      motion: filter.motion.into(),
      overlay: filter.overlay.into(),
      added_only: filter.added_only,
      include_synthetic_tags: filter.include_synthetic_tags,
      max_tag_terms: filter
        .max_tag_terms
        .map(|limit| usize::try_from(limit).unwrap_or(usize::MAX)),
    }
  }
}

/// One validated emote returned from 7TV discovery.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct DiscoveryEmote {
  /// 7TV emote ID.
  pub id: String,
  /// Display name.
  pub name: String,
  /// Thumbnail path or URL.
  pub image: String,
  /// Optional distinct higher-resolution preview path or URL.
  pub preview: Option<String>,
  /// Whether the emote is animated.
  pub animated: bool,
  /// Whether the emote is zero-width overlaying.
  pub overlay: bool,
  /// Trimmed deduplicated tags.
  pub tags: Vec<String>,
}

impl From<CoreDiscoveryEmote> for DiscoveryEmote {
  fn from(e: CoreDiscoveryEmote) -> Self {
    Self {
      id: e.id,
      name: e.name,
      image: e.image,
      preview: e.preview,
      animated: e.animated,
      overlay: e.overlay,
      tags: e.tags,
    }
  }
}

impl From<DiscoveryEmote> for CoreDiscoveryEmote {
  fn from(e: DiscoveryEmote) -> Self {
    Self {
      id: e.id,
      name: e.name,
      image: e.image,
      preview: e.preview,
      animated: e.animated,
      overlay: e.overlay,
      tags: e.tags,
    }
  }
}

/// Parsed page of public 7TV emotes.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct DiscoveryPage {
  /// Total number of pages reported by 7TV.
  pub page_count: u32,
  /// Accepted safe emotes from this page.
  pub emotes: Vec<DiscoveryEmote>,
}

impl From<CoreDiscoveryPage> for DiscoveryPage {
  fn from(page: CoreDiscoveryPage) -> Self {
    Self {
      page_count: page.page_count,
      emotes: page.emotes.into_iter().map(Into::into).collect(),
    }
  }
}

impl From<DiscoveryPage> for CoreDiscoveryPage {
  fn from(page: DiscoveryPage) -> Self {
    Self {
      page_count: page.page_count,
      emotes: page.emotes.into_iter().map(Into::into).collect(),
    }
  }
}

/// Outcome of decoding a `/app/v1/catalog` payload.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum ServerCatalogOutcome {
  /// Validated catalog page.
  Catalog {
    /// Decoded catalog page.
    page: CatalogPage,
  },
  /// Server message returned without an `emotes` array.
  Message {
    /// User-facing status message.
    message: String,
  },
}

impl From<BridgeServerCatalogOutcome> for ServerCatalogOutcome {
  fn from(outcome: BridgeServerCatalogOutcome) -> Self {
    match outcome {
      BridgeServerCatalogOutcome::Catalog(page) => Self::Catalog { page: page.into() },
      BridgeServerCatalogOutcome::Message(message) => Self::Message { message },
    }
  }
}

// ---------------------------------------------------------------------------
// Catalog Sync & Guess Records / Enums
// ---------------------------------------------------------------------------

/// Current phase of the catalog watch WebSocket connection.
#[derive(Clone, Copy, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum WatchStatus {
  /// Watch loop has not been started yet.
  Idle,
  /// Fetching a one-use ticket or establishing the WebSocket connection.
  Connecting,
  /// Ticket accepted (`watching` received); listening for invalidations.
  Live,
  /// Temporarily disconnected; waiting `delay_ms` before retrying.
  Disconnected {
    /// Zero-based backoff attempt index that produced `delay_ms`.
    attempt: u32,
    /// Scheduled retry delay in milliseconds.
    delay_ms: u64,
  },
  /// Permanently stopped (explicit stop or non-member/auth rejection).
  Stopped,
}

impl From<CoreWatchStatus> for WatchStatus {
  fn from(status: CoreWatchStatus) -> Self {
    match status {
      CoreWatchStatus::Idle => Self::Idle,
      CoreWatchStatus::Connecting => Self::Connecting,
      CoreWatchStatus::Live => Self::Live,
      CoreWatchStatus::Disconnected { attempt, delay_ms } => {
        Self::Disconnected { attempt, delay_ms }
      }
      CoreWatchStatus::Stopped => Self::Stopped,
    }
  }
}

/// Input event fed into `WatchReducerHandle` or `CatalogSyncHandle`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum WatchEventInput {
  /// Start or restart watching.
  Start,
  /// `/app/v1/catalog/watch` issued a one-use ticket.
  TicketIssued {
    /// One-use ticket to send once the socket opens.
    ticket: String,
  },
  /// `/app/v1/catalog/watch` rejected the caller (non-member or `401`).
  TicketRejectedAuth,
  /// `/app/v1/catalog/watch` failed with a transient network or 5xx error.
  TicketTransientError,
  /// WebSocket transport opened cleanly.
  SocketOpen,
  /// Valid JSON frame decoded from `/app/v1/catalog/ws`.
  Frame {
    /// Decoded watch frame.
    watch_event: WatchEvent,
  },
  /// Non-JSON or unexpected WebSocket frame received.
  MalformedFrame,
  /// WebSocket transport closed.
  SocketClosed,
  /// Backoff retry timer expired.
  RetryTimerFired,
  /// Stop watching (for example, guild switch or teardown).
  Stop,
}

impl From<WatchEventInput> for CoreWatchEventInput {
  fn from(input: WatchEventInput) -> Self {
    match input {
      WatchEventInput::Start => Self::Start,
      WatchEventInput::TicketIssued { ticket } => Self::TicketIssued { ticket },
      WatchEventInput::TicketRejectedAuth => Self::TicketRejectedAuth,
      WatchEventInput::TicketTransientError => Self::TicketTransientError,
      WatchEventInput::SocketOpen => Self::SocketOpen,
      WatchEventInput::Frame { watch_event } => Self::Frame(watch_event.into()),
      WatchEventInput::MalformedFrame => Self::MalformedFrame,
      WatchEventInput::SocketClosed => Self::SocketClosed,
      WatchEventInput::RetryTimerFired => Self::RetryTimerFired,
      WatchEventInput::Stop => Self::Stop,
    }
  }
}

/// Side effect emitted by `WatchReducerHandle`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum WatchEffect {
  /// Request a fresh one-use ticket via `POST /app/v1/catalog/watch`.
  FetchTicket,
  /// Open a WebSocket connection to `/app/v1/catalog/ws`.
  OpenSocket,
  /// Send the watch command carrying `ticket`.
  SendWatch {
    /// One-use watch ticket.
    ticket: String,
  },
  /// Close the active WebSocket connection.
  CloseSocket,
  /// Reload the guild catalog from `POST /app/v1/catalog`.
  RefreshCatalog,
  /// Schedule `RetryTimerFired` after `delay_ms`.
  ScheduleRetry {
    /// Delay in milliseconds (`1000..=30000`).
    delay_ms: u64,
  },
}

impl From<CoreWatchEffect> for WatchEffect {
  fn from(effect: CoreWatchEffect) -> Self {
    match effect {
      CoreWatchEffect::FetchTicket => Self::FetchTicket,
      CoreWatchEffect::OpenSocket => Self::OpenSocket,
      CoreWatchEffect::SendWatch { ticket } => Self::SendWatch { ticket },
      CoreWatchEffect::CloseSocket => Self::CloseSocket,
      CoreWatchEffect::RefreshCatalog => Self::RefreshCatalog,
      CoreWatchEffect::ScheduleRetry { delay_ms } => Self::ScheduleRetry { delay_ms },
    }
  }
}

/// Output of a watch reducer transition.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct WatchTransition {
  /// Updated watch status after applying the input.
  pub status: WatchStatus,
  /// Ordered side effects to perform.
  pub effects: Vec<WatchEffect>,
}

impl From<CoreWatchTransition> for WatchTransition {
  fn from(t: CoreWatchTransition) -> Self {
    Self {
      status: t.status.into(),
      effects: t.effects.into_iter().map(Into::into).collect(),
    }
  }
}

/// Summary of applying a `/app/v1/emotes/batch` response to the selection set.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Record)]
pub struct BatchSummary {
  /// Number of items reported `ok: true`.
  pub succeeded: u32,
  /// Number of items reported `ok: false`.
  pub failed: u32,
  /// Remaining selected 7TV IDs (retaining only failed items).
  pub remaining_selected: Vec<String>,
}

impl From<CoreBatchSummary> for BatchSummary {
  fn from(summary: CoreBatchSummary) -> Self {
    Self {
      succeeded: u32::try_from(summary.succeeded).unwrap_or(u32::MAX),
      failed: u32::try_from(summary.failed).unwrap_or(u32::MAX),
      remaining_selected: summary.remaining_selected,
    }
  }
}

/// Outcome of a finished Guess match (`GamePhase::Final`).
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum MatchResult {
  /// No players joined or top score is `0`.
  NobodyScored,
  /// Two or more players share the highest positive score.
  Tie,
  /// A single player finished strictly ahead of everyone else with a positive score.
  Won {
    /// Winning player's Discord account ID.
    player_id: String,
  },
}

impl From<CoreMatchResult> for MatchResult {
  fn from(res: CoreMatchResult) -> Self {
    match res {
      CoreMatchResult::NobodyScored => Self::NobodyScored,
      CoreMatchResult::Tie => Self::Tie,
      CoreMatchResult::Won { player_id } => Self::Won { player_id },
    }
  }
}

/// Side effect emitted by `GuessStateHandle`.
#[derive(Clone, Debug, Eq, PartialEq, uniffi::Enum)]
pub enum GuessEffect {
  /// Acquire a join ticket and open `/app/v1/game/ws` for `room`.
  Connect {
    /// Target room code or instance ID.
    room: String,
  },
  /// Send a command over the active Guess WebSocket.
  SendCommand {
    /// Command payload to encode and send.
    command: GameCommand,
  },
  /// Close the active Guess WebSocket.
  CloseSocket,
  /// Schedule an automatic reconnect attempt after `delay_ms`.
  ScheduleReconnect {
    /// Delay in milliseconds (`1000`, `2000`, or `4000`).
    delay_ms: u64,
  },
}

impl From<CoreGuessEffect> for GuessEffect {
  fn from(effect: CoreGuessEffect) -> Self {
    match effect {
      CoreGuessEffect::Connect { room } => Self::Connect { room },
      CoreGuessEffect::SendCommand(cmd) => Self::SendCommand {
        command: cmd.into(),
      },
      CoreGuessEffect::CloseSocket => Self::CloseSocket,
      CoreGuessEffect::ScheduleReconnect { delay_ms } => Self::ScheduleReconnect { delay_ms },
    }
  }
}

// ---------------------------------------------------------------------------
// Exported Wire Functions
// ---------------------------------------------------------------------------

/// Maps a non-success HTTP status and optional JSON error body to [`ApiErrorInfo`].
#[uniffi::export]
#[must_use]
pub fn map_http_error(status: u16, body: Vec<u8>) -> ApiErrorInfo {
  bridge::map_http_error_bytes(status, &body).into()
}

/// Validates and decodes a `POST /app/v1/guilds` JSON response.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if `raw` does not match [`GuildsResponse`].
#[uniffi::export]
pub fn parse_guilds_response(raw: String) -> Result<GuildsResponse, BotgeCoreError> {
  bridge::decode_wire::<CoreGuildsResponse>(&raw, "guilds")
    .map(Into::into)
    .map_err(Into::into)
}

/// Validates and decodes a `POST /app/v1/catalog` JSON response.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if `raw` does not match [`CatalogPage`].
#[uniffi::export]
pub fn parse_catalog_page(raw: String) -> Result<CatalogPage, BotgeCoreError> {
  bridge::decode_wire::<CoreCatalogPage>(&raw, "catalog")
    .map(Into::into)
    .map_err(Into::into)
}

/// Validates and decodes a `POST /app/v1/emotes` JSON response.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if `raw` does not match [`AddEmoteResponse`].
#[uniffi::export]
pub fn parse_add_emote_response(raw: String) -> Result<AddEmoteResponse, BotgeCoreError> {
  bridge::decode_wire::<CoreAddEmoteResponse>(&raw, "add-emote")
    .map(Into::into)
    .map_err(Into::into)
}

/// Validates and decodes a `POST /app/v1/emotes/remove` JSON response.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if `raw` does not match [`RemoveEmoteResponse`].
#[uniffi::export]
pub fn parse_remove_emote_response(raw: String) -> Result<RemoveEmoteResponse, BotgeCoreError> {
  bridge::decode_wire::<CoreRemoveEmoteResponse>(&raw, "remove-emote")
    .map(Into::into)
    .map_err(Into::into)
}

/// Validates a `POST /app/v1/emotes/batch` array against `requested_ids`.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if `raw` is not a JSON array.
#[uniffi::export]
pub fn parse_emote_changes(
  raw: String,
  requested_ids: Vec<String>,
) -> Result<ParsedEmoteChanges, BotgeCoreError> {
  bridge::parse_emote_changes_list(&raw, &requested_ids)
    .map(Into::into)
    .map_err(Into::into)
}

/// Strictly decodes a `POST /app/v1/emotes/batch` JSON array into [`EmoteChange`] items.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if `raw` does not match a list of [`EmoteChange`].
#[uniffi::export]
pub fn parse_emote_changes_strict(raw: String) -> Result<Vec<EmoteChange>, BotgeCoreError> {
  bridge::decode_wire::<Vec<CoreEmoteChange>>(&raw, "emote-changes")
    .map(|items| items.into_iter().map(Into::into).collect())
    .map_err(Into::into)
}

/// Validates and decodes a `VoiceSettingsResponse` JSON payload.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if `raw` does not match [`VoiceSettingsResponse`].
#[uniffi::export]
pub fn parse_voice_settings_response(raw: String) -> Result<VoiceSettingsResponse, BotgeCoreError> {
  bridge::decode_wire::<CoreVoiceSettingsResponse>(&raw, "voice-settings")
    .map(Into::into)
    .map_err(Into::into)
}

/// Validates and decodes an `EmoteSettingsResponse` JSON payload.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if `raw` does not match [`EmoteSettingsResponse`].
#[uniffi::export]
pub fn parse_emote_settings_response(raw: String) -> Result<EmoteSettingsResponse, BotgeCoreError> {
  bridge::decode_wire::<CoreEmoteSettingsResponse>(&raw, "emote-settings")
    .map(Into::into)
    .map_err(Into::into)
}

/// Validates and decodes a `BorderResponse` JSON payload.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if `raw` does not match [`BorderResponse`].
#[uniffi::export]
pub fn parse_border_response(raw: String) -> Result<BorderResponse, BotgeCoreError> {
  bridge::decode_wire::<CoreBorderResponse>(&raw, "border")
    .map(Into::into)
    .map_err(Into::into)
}

/// Validates and decodes a `CatalogHistoryResponse` JSON payload.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if `raw` does not match [`CatalogHistoryResponse`].
#[uniffi::export]
pub fn parse_catalog_history_response(
  raw: String,
) -> Result<CatalogHistoryResponse, BotgeCoreError> {
  bridge::decode_wire::<CoreCatalogHistoryResponse>(&raw, "catalog-history")
    .map(Into::into)
    .map_err(Into::into)
}

/// Validates and decodes a `CatalogPreview` JSON payload.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if `raw` does not match [`CatalogPreview`].
#[uniffi::export]
pub fn parse_catalog_preview(raw: String) -> Result<CatalogPreview, BotgeCoreError> {
  bridge::decode_wire::<CoreCatalogPreview>(&raw, "catalog-preview")
    .map(Into::into)
    .map_err(Into::into)
}

/// Validates and decodes a `RestoredCatalogResponse` JSON payload.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if `raw` does not match [`RestoredCatalogResponse`].
#[uniffi::export]
pub fn parse_restored_catalog_response(
  raw: String,
) -> Result<RestoredCatalogResponse, BotgeCoreError> {
  bridge::decode_wire::<CoreRestoredCatalogResponse>(&raw, "catalog-restored")
    .map(Into::into)
    .map_err(Into::into)
}

/// Validates and decodes a `WatchTicket` JSON payload.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if `raw` does not match [`WatchTicket`].
#[uniffi::export]
pub fn parse_watch_ticket(raw: String) -> Result<WatchTicket, BotgeCoreError> {
  bridge::decode_wire::<CoreWatchTicket>(&raw, "watch-ticket")
    .map(Into::into)
    .map_err(Into::into)
}

/// Validates and decodes a `WatchEvent` JSON frame.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if `raw` does not match [`WatchEvent`].
#[uniffi::export]
pub fn parse_watch_event(raw: String) -> Result<WatchEvent, BotgeCoreError> {
  bridge::decode_wire::<CoreWatchEvent>(&raw, "watch-event")
    .map(Into::into)
    .map_err(Into::into)
}

/// Validates and decodes a `GameTicket` JSON payload.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if `raw` does not match [`GameTicket`].
#[uniffi::export]
pub fn parse_game_ticket(raw: String) -> Result<GameTicket, BotgeCoreError> {
  bridge::decode_wire::<CoreGameTicket>(&raw, "game-ticket")
    .map(Into::into)
    .map_err(Into::into)
}

/// Validates and decodes a `GameMessage` JSON frame.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if `raw` does not match [`GameMessage`].
#[uniffi::export]
pub fn parse_game_message(raw: String) -> Result<GameMessage, BotgeCoreError> {
  bridge::decode_wire::<CoreGameMessage>(&raw, "game-message")
    .map(Into::into)
    .map_err(Into::into)
}

/// Encodes a [`GuildRequest`] as JSON.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if serialization fails.
#[uniffi::export]
pub fn encode_guild_request(req: GuildRequest) -> Result<String, BotgeCoreError> {
  let core: CoreGuildRequest = req.into();
  bridge::encode_wire(&core, "guild-request").map_err(Into::into)
}

/// Encodes a [`ChangeEmoteRequest`] as JSON.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if serialization fails.
#[uniffi::export]
pub fn encode_change_emote_request(req: ChangeEmoteRequest) -> Result<String, BotgeCoreError> {
  let core: CoreChangeEmoteRequest = req.into();
  bridge::encode_wire(&core, "change-emote-request").map_err(Into::into)
}

/// Encodes a [`ChangeEmotesRequest`] as JSON.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if serialization fails.
#[uniffi::export]
pub fn encode_change_emotes_request(req: ChangeEmotesRequest) -> Result<String, BotgeCoreError> {
  let core: CoreChangeEmotesRequest = req.into();
  bridge::encode_wire(&core, "change-emotes-request").map_err(Into::into)
}

/// Encodes a [`SaveVoiceSettingsRequest`] as JSON.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if serialization fails.
#[uniffi::export]
pub fn encode_save_voice_settings_request(
  req: SaveVoiceSettingsRequest,
) -> Result<String, BotgeCoreError> {
  let core: CoreSaveVoiceSettingsRequest = req.into();
  bridge::encode_wire(&core, "save-voice-settings-request").map_err(Into::into)
}

/// Encodes a [`SaveEmoteSettingsRequest`] as JSON.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if serialization fails.
#[uniffi::export]
pub fn encode_save_emote_settings_request(
  req: SaveEmoteSettingsRequest,
) -> Result<String, BotgeCoreError> {
  let core: CoreSaveEmoteSettingsRequest = req.into();
  bridge::encode_wire(&core, "save-emote-settings-request").map_err(Into::into)
}

/// Encodes a [`SaveBorderRequest`] as JSON.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if serialization fails.
#[uniffi::export]
pub fn encode_save_border_request(req: SaveBorderRequest) -> Result<String, BotgeCoreError> {
  let core: CoreSaveBorderRequest = req.into();
  bridge::encode_wire(&core, "save-border-request").map_err(Into::into)
}

/// Encodes a [`PreviewRevisionRequest`] as JSON.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if serialization fails.
#[uniffi::export]
pub fn encode_preview_revision_request(
  req: PreviewRevisionRequest,
) -> Result<String, BotgeCoreError> {
  let core: CorePreviewRevisionRequest = req.into();
  bridge::encode_wire(&core, "preview-revision-request").map_err(Into::into)
}

/// Encodes a [`ConfirmRestoreRequest`] as JSON.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if serialization fails.
#[uniffi::export]
pub fn encode_confirm_restore_request(
  req: ConfirmRestoreRequest,
) -> Result<String, BotgeCoreError> {
  let core: CoreConfirmRestoreRequest = req.into();
  bridge::encode_wire(&core, "confirm-restore-request").map_err(Into::into)
}

/// Encodes a [`JoinGameRequest`] as JSON.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if serialization fails.
#[uniffi::export]
pub fn encode_join_game_request(req: JoinGameRequest) -> Result<String, BotgeCoreError> {
  let core: CoreJoinGameRequest = req.into();
  bridge::encode_wire(&core, "join-game-request").map_err(Into::into)
}

/// Encodes a [`WatchCommand`] as JSON.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if serialization fails.
#[uniffi::export]
pub fn encode_watch_command(cmd: WatchCommand) -> Result<String, BotgeCoreError> {
  let core: CoreWatchCommand = cmd.into();
  bridge::encode_wire(&core, "watch-command").map_err(Into::into)
}

/// Encodes a [`GameCommand`] as JSON.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if serialization fails.
#[uniffi::export]
pub fn encode_game_command(cmd: GameCommand) -> Result<String, BotgeCoreError> {
  let core: CoreGameCommand = cmd.into();
  bridge::encode_wire(&core, "game-command").map_err(Into::into)
}

// ---------------------------------------------------------------------------
// Exported Validation Functions
// ---------------------------------------------------------------------------

/// Validates a 7TV emote or set ID (24 ASCII hex chars or 26 ASCII alphanumeric chars).
#[uniffi::export]
#[must_use]
pub fn is_valid_seventv_id(id: String) -> bool {
  bridge::valid_seventv_id(&id)
}

/// Extracts a validated 7TV emote ID from a `https://7tv.app/emotes/{id}` URL.
#[uniffi::export]
#[must_use]
pub fn parse_seventv_emote_url(raw: String) -> Option<String> {
  bridge::seventv_emote_url_id(&raw)
}

/// Validates a Discord numeric snowflake string (`17..=20` ASCII digits after trimming).
///
/// # Errors
///
/// Returns [`BotgeCoreError::Validation`] when empty or invalid.
#[uniffi::export]
pub fn validate_snowflake(raw: String, label: String) -> Result<String, BotgeCoreError> {
  bridge::validate_snowflake_bridge(&raw, &label).map_err(Into::into)
}

/// Parses a Discord ID in canonical non-zero decimal form.
#[uniffi::export]
#[must_use]
pub fn discord_id(raw: String) -> Option<u64> {
  bridge::parse_discord_id(&raw)
}

/// Validates a bearer token (`1..=2048` ASCII characters in `[A-Za-z0-9_.\-~+/=]`).
#[uniffi::export]
#[must_use]
pub fn is_valid_bearer_token(raw: String) -> bool {
  bridge::valid_bearer_token(&raw)
}

/// Normalizes a Botge server base URL under `policy`.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Validation`] if the URL is empty, malformed, or violates `policy`.
#[uniffi::export]
pub fn normalize_api_base_url(
  raw: String,
  policy: ServerUrlPolicy,
) -> Result<NormalizedUrl, BotgeCoreError> {
  bridge::normalize_api_base_url_bridge(&raw, policy.into())
    .map(Into::into)
    .map_err(Into::into)
}

/// Normalizes a border hex color input to uppercase `RRGGBB` or empty string.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Validation`] if `raw` is neither blank nor six hex digits.
#[uniffi::export]
pub fn normalize_border_hex(raw: String) -> Result<String, BotgeCoreError> {
  bridge::normalize_border_hex_bridge(&raw).map_err(Into::into)
}

/// Converts a border hex color into CSS `#rrggbb`, or `None` when empty or invalid.
#[uniffi::export]
#[must_use]
pub fn border_css_hex(server_hex: String) -> Option<String> {
  bridge::border_css_hex_bridge(&server_hex)
}

/// Returns `true` when `token` is eligible as a `/emote-compose` token.
#[uniffi::export]
#[must_use]
pub fn is_compose_token(token: String) -> bool {
  bridge::compose_token_valid(&token)
}

/// Returns `true` when `token` is a valid round-image token.
#[uniffi::export]
#[must_use]
pub fn is_valid_game_image_token(token: String) -> bool {
  bridge::game_image_token_valid(&token)
}

/// Resolves a relative `/7tv-cdn/...` path into an allowlisted `https://cdn.7tv.app/...` URL.
#[uniffi::export]
#[must_use]
pub fn resolve_cdn_image_url(path: String, policy: CdnUrlPolicy, animated: bool) -> Option<String> {
  bridge::resolve_cdn_image_url_bridge(&path, policy.into(), animated)
}

/// Parses a Guess room code into normalized code and `app-{code}` instance ID.
#[uniffi::export]
#[must_use]
pub fn parse_game_room_code(raw: String) -> Option<RoomCodeInfo> {
  bridge::parse_game_room_code_bridge(&raw).map(Into::into)
}

/// Derives a 6-character Guess room code from 6 random bytes.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Validation`] if `bytes.len() != 6`.
#[uniffi::export]
pub fn room_code_from_random_bytes(bytes: Vec<u8>) -> Result<RoomCodeInfo, BotgeCoreError> {
  bridge::room_code_from_random_bytes_bridge(&bytes)
    .map(Into::into)
    .map_err(Into::into)
}

// ---------------------------------------------------------------------------
// Exported OAuth Functions & Handle
// ---------------------------------------------------------------------------

/// Parses a Discord `/oauth2/token` HTTP response into [`OAuthTokens`].
///
/// # Errors
///
/// Returns [`BotgeCoreError::Token`] for non-2xx statuses or malformed JSON.
#[uniffi::export]
pub fn parse_discord_token_response(
  status: u16,
  body: String,
  now_secs: u64,
) -> Result<OAuthTokens, BotgeCoreError> {
  bridge::parse_discord_token_response_bridge(status, &body, now_secs)
    .map(Into::into)
    .map_err(Into::into)
}

/// Parses an Activity `/botge-api/auth` HTTP response into [`ActivityAccessToken`].
///
/// # Errors
///
/// Returns [`BotgeCoreError::Api`] for non-2xx statuses or malformed JSON.
#[uniffi::export]
pub fn parse_activity_access_token(
  status: u16,
  body: String,
  now_ms: u64,
) -> Result<ActivityAccessToken, BotgeCoreError> {
  bridge::parse_activity_access_token_bridge(status, &body, now_ms)
    .map(Into::into)
    .map_err(Into::into)
}

/// Encodes `bytes` as unpadded base64url.
#[uniffi::export]
#[must_use]
pub fn base64url_no_pad(bytes: Vec<u8>) -> String {
  bridge::encode_base64url_no_pad(&bytes)
}

/// Constant-time string comparison.
#[uniffi::export]
#[must_use]
pub fn constant_time_eq(left: String, right: String) -> bool {
  bridge::constant_time_str_eq(&left, &right)
}

/// Checks whether a token expiring at `expires_at` is expiring at `now_secs` within `margin_secs`.
#[uniffi::export]
#[must_use]
pub fn is_token_expiring(expires_at: u64, now_secs: u64, margin_secs: u64) -> bool {
  bridge::token_expiring(expires_at, now_secs, margin_secs)
}

/// Builds a Discord `OAuth2` PKCE authorization URL.
///
/// # Errors
///
/// Returns [`BotgeCoreError::OAuthCallback`] if `authorize_endpoint` is invalid.
#[uniffi::export]
pub fn build_authorize_url(
  authorize_endpoint: String,
  client_id: String,
  redirect_uri: String,
  code_challenge: String,
  state: String,
) -> Result<String, BotgeCoreError> {
  bridge::build_authorize_url_bridge(
    &authorize_endpoint,
    &client_id,
    &redirect_uri,
    &code_challenge,
    &state,
  )
  .map_err(Into::into)
}

/// Builds key-value form pairs for authorization-code token exchange.
#[uniffi::export]
#[must_use]
pub fn build_token_exchange_form(
  client_id: String,
  code: String,
  redirect_uri: String,
  code_verifier: String,
) -> Vec<FormPair> {
  bridge::build_token_exchange_form_bridge(&client_id, &code, &redirect_uri, &code_verifier)
    .into_iter()
    .map(|(key, value)| FormPair { key, value })
    .collect()
}

/// Builds key-value form pairs for refresh-token renewal.
#[uniffi::export]
#[must_use]
pub fn build_refresh_form(client_id: String, refresh_token: String) -> Vec<FormPair> {
  bridge::build_refresh_form_bridge(&client_id, &refresh_token)
    .into_iter()
    .map(|(key, value)| FormPair { key, value })
    .collect()
}

/// Builds key-value form pairs for token revocation.
#[uniffi::export]
#[must_use]
pub fn build_revoke_form(client_id: String, access_token: String) -> Vec<FormPair> {
  bridge::build_revoke_form_bridge(&client_id, &access_token)
    .into_iter()
    .map(|(key, value)| FormPair { key, value })
    .collect()
}

/// Validates a Discord OAuth redirect URL against `expected_state`.
///
/// # Errors
///
/// Returns [`BotgeCoreError::OAuthCallback`] on state mismatch, denial, or missing code.
#[uniffi::export]
pub fn validate_oauth_callback(
  redirect_url: String,
  expected_state: String,
) -> Result<String, BotgeCoreError> {
  bridge::validate_oauth_callback_bridge(&redirect_url, &expected_state).map_err(Into::into)
}

/// Validates a Discord OAuth redirect URL against `expected_redirect` and `expected_state`.
///
/// # Errors
///
/// Returns [`BotgeCoreError::OAuthCallback`] on redirect mismatch, state mismatch, denial, or
/// missing code.
#[uniffi::export]
pub fn validate_oauth_callback_with_redirect(
  redirect_url: String,
  expected_redirect: String,
  expected_state: String,
) -> Result<String, BotgeCoreError> {
  bridge::validate_oauth_callback_with_redirect_bridge(
    &redirect_url,
    &expected_redirect,
    &expected_state,
  )
  .map_err(Into::into)
}

/// Thread-safe `UniFFI` handle for `AuthSessionReducer`.
#[derive(Debug, uniffi::Object)]
pub struct AuthSessionHandle {
  inner: AuthSessionBridge,
}

#[uniffi::export]
impl AuthSessionHandle {
  /// Creates an empty signed-out session reducer with `margin_secs` renewal margin.
  #[uniffi::constructor]
  #[must_use]
  pub fn new(margin_secs: u32) -> Self {
    Self {
      inner: AuthSessionBridge::new(u64::from(margin_secs)),
    }
  }

  /// Returns `true` when tokens are currently held.
  #[must_use]
  pub fn is_signed_in(&self) -> bool {
    self.inner.is_signed_in()
  }

  /// Returns the current session epoch.
  #[must_use]
  pub fn epoch(&self) -> u64 {
    self.inner.epoch()
  }

  /// Returns the current tokens, if signed in.
  #[must_use]
  pub fn tokens(&self) -> Option<OAuthTokens> {
    self.inner.tokens().map(Into::into)
  }

  /// Installs fresh tokens on login or restore.
  pub fn sign_in(&self, tokens: OAuthTokens) {
    self.inner.sign_in(tokens.into());
  }

  /// Clears stored tokens and returns the previous access token (if any).
  #[must_use]
  pub fn sign_out(&self) -> Option<String> {
    self.inner.sign_out()
  }

  /// Checks token validity or starts/coalesces a refresh.
  #[must_use]
  pub fn ensure_valid_token(&self, now_secs: u64) -> EnsureTokenOutcome {
    self.inner.ensure_valid_token(now_secs).into()
  }

  /// Forces an immediate refresh after `401 oauth_expired`.
  #[must_use]
  pub fn force_refresh(&self) -> EnsureTokenOutcome {
    self.inner.force_refresh().into()
  }

  /// Completes an in-flight refresh for `epoch`, returning `Some(tokens)` when applied or `None`
  /// when discarded due to sign-out.
  #[must_use]
  pub fn complete_refresh(&self, epoch: u64, new_tokens: OAuthTokens) -> Option<OAuthTokens> {
    self
      .inner
      .complete_refresh(epoch, new_tokens.into())
      .map(Into::into)
  }

  /// Handles a failed in-flight refresh, returning `true` when it signed the user out.
  #[must_use]
  pub fn fail_refresh(&self, epoch: u64, rejected: bool) -> bool {
    self.inner.fail_refresh(epoch, rejected)
  }

  /// Grants at most one retry per issued token on `401 oauth_expired`.
  #[must_use]
  pub fn should_retry_oauth_expired(&self) -> bool {
    self.inner.should_retry_oauth_expired()
  }
}

// ---------------------------------------------------------------------------
// Exported Discovery Functions & Handle
// ---------------------------------------------------------------------------

/// Builds the 7TV GraphQL discovery request serialized as JSON.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if JSON serialization fails.
#[uniffi::export]
pub fn build_discovery_request(
  mode: DiscoveryMode,
  page: u32,
  filter: EmoteFilter,
) -> Result<String, BotgeCoreError> {
  let core_filter: CoreEmoteFilter = filter.into();
  bridge::build_discovery_request_json(mode.into(), page, &core_filter).map_err(Into::into)
}

/// Parses a 7TV v4 GraphQL discovery response under `origin`.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if the response is invalid or reports GraphQL errors.
#[uniffi::export]
pub fn parse_seventv_page(raw: String, origin: CdnOrigin) -> Result<DiscoveryPage, BotgeCoreError> {
  bridge::parse_seventv_page_bridge(&raw, origin.into())
    .map(Into::into)
    .map_err(Into::into)
}

/// Normalizes up to 32 distinct trimmed emote tags from a JSON array string.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if `raw_json` is not valid JSON.
#[uniffi::export]
pub fn parse_emote_tags(raw_json: String) -> Result<Vec<String>, BotgeCoreError> {
  bridge::parse_emote_tags_bridge(&raw_json).map_err(Into::into)
}

/// Validates a demo or server catalog JSON array.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] if the payload is not an array or any entry is invalid.
#[uniffi::export]
pub fn parse_catalog_snapshot(
  raw: String,
  mode: CatalogParseMode,
) -> Result<Vec<CatalogEmote>, BotgeCoreError> {
  bridge::parse_catalog_snapshot_bridge(&raw, mode.into())
    .map(|items| items.into_iter().map(Into::into).collect())
    .map_err(Into::into)
}

/// Validates a full `/app/v1/catalog` payload.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Malformed`] when `emotes` is an array containing an invalid entry.
#[uniffi::export]
pub fn parse_server_catalog(raw: String) -> Result<ServerCatalogOutcome, BotgeCoreError> {
  bridge::parse_server_catalog_bridge(&raw)
    .map(Into::into)
    .map_err(Into::into)
}

/// Filters `emotes` according to `filter`.
#[uniffi::export]
#[must_use]
pub fn filter_catalog_emotes(emotes: Vec<CatalogEmote>, filter: EmoteFilter) -> Vec<CatalogEmote> {
  let core_emotes: Vec<CoreCatalogEmote> = emotes.into_iter().map(Into::into).collect();
  let core_filter: CoreEmoteFilter = filter.into();
  bridge::filter_catalog_emotes_bridge(core_emotes, &core_filter)
    .into_iter()
    .map(Into::into)
    .collect()
}

/// Tests whether `emote` matches `filter`.
#[uniffi::export]
#[must_use]
pub fn filter_matches_emote(filter: EmoteFilter, emote: CatalogEmote) -> bool {
  let core_filter: CoreEmoteFilter = filter.into();
  let core_emote: CoreCatalogEmote = emote.into();
  bridge::filter_matches_emote_bridge(&core_filter, &core_emote)
}

/// Computes synthetic display tags (`source`, `Animated`/`Static`, `Overlaying`/`Regular`, `Added`).
#[uniffi::export]
#[must_use]
pub fn synthetic_tags(emote: CatalogEmote) -> Vec<String> {
  let core_emote: CoreCatalogEmote = emote.into();
  bridge::synthetic_tags_bridge(&core_emote)
}

/// Applies the server catalog's `added` state and `compose_token` to discovery emotes.
#[uniffi::export]
#[must_use]
pub fn resolve_discovery_against_catalog(
  discovery: Vec<DiscoveryEmote>,
  catalog: Vec<CatalogEmote>,
  can_compose_discovery: bool,
) -> Vec<CatalogEmote> {
  let core_discovery: Vec<CoreDiscoveryEmote> = discovery.into_iter().map(Into::into).collect();
  let core_catalog: Vec<CoreCatalogEmote> = catalog.into_iter().map(Into::into).collect();
  bridge::resolve_discovery_against_catalog_bridge(
    &core_discovery,
    &core_catalog,
    can_compose_discovery,
  )
  .into_iter()
  .map(Into::into)
  .collect()
}

/// Converts a [`DiscoveryEmote`] into a [`CatalogEmote`].
#[uniffi::export]
#[must_use]
pub fn discovery_emote_to_catalog(emote: DiscoveryEmote) -> CatalogEmote {
  let core_discovery: CoreDiscoveryEmote = emote.into();
  let core_catalog: CoreCatalogEmote = core_discovery.into();
  core_catalog.into()
}

/// Thread-safe `UniFFI` handle for `DiscoveryCache`.
#[derive(Debug, uniffi::Object)]
pub struct DiscoveryCacheHandle {
  inner: DiscoveryCacheBridge,
}

#[uniffi::export]
impl DiscoveryCacheHandle {
  /// Creates an empty discovery cache with `ttl_secs` and `max_entries` cap.
  #[uniffi::constructor]
  #[must_use]
  pub fn new(ttl_secs: u64, max_entries: u32) -> Self {
    let cap = usize::try_from(max_entries).unwrap_or(usize::MAX);
    Self {
      inner: DiscoveryCacheBridge::new(ttl_secs, cap),
    }
  }

  /// Advances and returns a new monotonic request ticket.
  #[must_use]
  pub fn begin_request(&self) -> u64 {
    self.inner.begin_request()
  }

  /// Returns the current monotonic request ticket.
  #[must_use]
  pub fn ticket(&self) -> u64 {
    self.inner.ticket()
  }

  /// Returns the active discovery emotes currently displayed.
  #[must_use]
  pub fn active_emotes(&self) -> Vec<DiscoveryEmote> {
    self
      .inner
      .active_emotes()
      .into_iter()
      .map(Into::into)
      .collect()
  }

  /// Returns the active 1-based page number (`0` before any load).
  #[must_use]
  pub fn active_page(&self) -> u32 {
    self.inner.active_page()
  }

  /// Returns whether another page is available after `active_page`.
  #[must_use]
  pub fn has_more(&self) -> bool {
    self.inner.has_more()
  }

  /// Clears all cached discovery entries.
  pub fn clear(&self) {
    self.inner.clear();
  }

  /// Looks up a fresh cached entry for `(mode, filter)` at `now_secs`.
  #[must_use]
  pub fn try_apply_cached(
    &self,
    mode: DiscoveryMode,
    filter: EmoteFilter,
    now_secs: u64,
  ) -> Option<Vec<DiscoveryEmote>> {
    let core_filter: CoreEmoteFilter = filter.into();
    self
      .inner
      .try_apply_cached(mode.into(), &core_filter, now_secs)
      .map(|items| items.into_iter().map(Into::into).collect())
  }

  /// Applies a fetched `page` when `ticket` matches, updating cache and returning merged emotes.
  #[expect(
    clippy::too_many_arguments,
    reason = "UniFFI method mirrors DiscoveryCache::apply_page without extra wrapper records"
  )]
  #[must_use]
  pub fn apply_page(
    &self,
    ticket: u64,
    mode: DiscoveryMode,
    filter: EmoteFilter,
    page_num: u32,
    page: DiscoveryPage,
    now_secs: u64,
  ) -> Option<Vec<DiscoveryEmote>> {
    let core_filter: CoreEmoteFilter = filter.into();
    let core_page: CoreDiscoveryPage = page.into();
    self
      .inner
      .apply_page(
        ticket,
        mode.into(),
        &core_filter,
        page_num,
        &core_page,
        now_secs,
      )
      .map(|items| items.into_iter().map(Into::into).collect())
  }
}

// ---------------------------------------------------------------------------
// Exported Catalog Sync Functions & Handles
// ---------------------------------------------------------------------------

/// Computes the bounded watch reconnect delay in seconds (`min(2^attempt, 30)`).
#[uniffi::export]
#[must_use]
pub fn watch_delay_secs(attempt: u32) -> u64 {
  bridge::catalog_watch_delay_secs(attempt)
}

/// Computes the bounded watch reconnect delay in milliseconds (`1000..=30000`).
#[uniffi::export]
#[must_use]
pub fn watch_delay_ms(attempt: u32) -> u64 {
  bridge::catalog_watch_delay_ms(attempt)
}

/// Converts an `http(s)` Botge base URL into the `/app/v1/catalog/ws` WebSocket URL.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Validation`] if `api_base_url` is invalid or uses a non-HTTP scheme.
#[uniffi::export]
pub fn watch_ws_url(api_base_url: String) -> Result<String, BotgeCoreError> {
  bridge::catalog_watch_ws_url(&api_base_url).map_err(Into::into)
}

/// Converts an `http(s)` Botge base URL into the `/app/v1/{suffix}` WebSocket URL.
///
/// # Errors
///
/// Returns [`BotgeCoreError::Validation`] if `api_base_url` is invalid or uses a non-HTTP scheme.
#[uniffi::export]
pub fn socket_ws_url(api_base_url: String, suffix: String) -> Result<String, BotgeCoreError> {
  bridge::catalog_socket_ws_url(&api_base_url, &suffix).map_err(Into::into)
}

/// Thread-safe `UniFFI` handle for `WatchReducer`.
#[derive(Debug, Default, uniffi::Object)]
pub struct WatchReducerHandle {
  inner: WatchReducerBridge,
}

#[uniffi::export]
impl WatchReducerHandle {
  /// Creates an idle watch reducer.
  #[uniffi::constructor]
  #[must_use]
  pub fn new() -> Self {
    Self {
      inner: WatchReducerBridge::new(),
    }
  }

  /// Returns the current [`WatchStatus`].
  #[must_use]
  pub fn status(&self) -> WatchStatus {
    self.inner.status().into()
  }

  /// Returns the current reconnect attempt counter.
  #[must_use]
  pub fn reconnect_attempt(&self) -> u32 {
    self.inner.reconnect_attempt()
  }

  /// Returns whether at least one `watching` confirmation has been seen.
  #[must_use]
  pub fn connected_before(&self) -> bool {
    self.inner.connected_before()
  }

  /// Advances the watch state machine for `input`.
  #[must_use]
  pub fn step(&self, input: WatchEventInput) -> WatchTransition {
    self.inner.step(input.into()).into()
  }
}

/// Thread-safe `UniFFI` handle for `CatalogSyncState`.
#[derive(Debug, Default, uniffi::Object)]
pub struct CatalogSyncHandle {
  inner: CatalogSyncBridge,
}

#[uniffi::export]
impl CatalogSyncHandle {
  /// Creates an empty catalog synchronization state.
  #[uniffi::constructor]
  #[must_use]
  pub fn new() -> Self {
    Self {
      inner: CatalogSyncBridge::new(),
    }
  }

  /// Returns the active guild ID, if any.
  #[must_use]
  pub fn guild_id(&self) -> Option<String> {
    self.inner.guild_id()
  }

  /// Returns the active catalog epoch.
  #[must_use]
  pub fn catalog_epoch(&self) -> u64 {
    self.inner.catalog_epoch()
  }

  /// Returns the latest applied catalog epoch, if any.
  #[must_use]
  pub fn loaded_epoch(&self) -> Option<u64> {
    self.inner.loaded_epoch()
  }

  /// Returns the currently loaded catalog page, if any.
  #[must_use]
  pub fn catalog(&self) -> Option<CatalogPage> {
    self.inner.catalog().map(Into::into)
  }

  /// Returns whether a catalog refresh is currently pending.
  #[must_use]
  pub fn needs_refresh(&self) -> bool {
    self.inner.needs_refresh()
  }

  /// Returns the selected 7TV emote IDs.
  #[must_use]
  pub fn selected_ids(&self) -> Vec<String> {
    self.inner.selected_ids()
  }

  /// Returns whether settings have unsaved edits.
  #[must_use]
  pub fn dirty_settings(&self) -> bool {
    self.inner.dirty_settings()
  }

  /// Returns the pending guild navigation blocked behind `dirty_settings`, if any.
  #[must_use]
  pub fn pending_nav(&self) -> Option<String> {
    self.inner.pending_nav()
  }

  /// Returns the embedded watch status.
  #[must_use]
  pub fn watch_status(&self) -> WatchStatus {
    self.inner.watch_status().into()
  }

  /// Returns the embedded watch reconnect attempt counter.
  #[must_use]
  pub fn watch_reconnect_attempt(&self) -> u32 {
    self.inner.watch_reconnect_attempt()
  }

  /// Returns whether the embedded watch reducer has previously connected.
  #[must_use]
  pub fn watch_connected_before(&self) -> bool {
    self.inner.watch_connected_before()
  }

  /// Feeds a watch event into the embedded watch reducer.
  #[must_use]
  pub fn step_watch(&self, input: WatchEventInput) -> WatchTransition {
    self.inner.step_watch(input.into()).into()
  }

  /// Requests switching to `guild_id`, returning `false` if blocked by dirty settings.
  #[must_use]
  pub fn select_guild(&self, guild_id: String) -> bool {
    self.inner.select_guild(guild_id)
  }

  /// Requests navigating to `target_guild` (deferring if `dirty_settings` is `true`).
  #[must_use]
  pub fn request_navigation(&self, target_guild: String) -> bool {
    self.inner.request_navigation(target_guild)
  }

  /// Marks settings as dirty.
  pub fn edit_settings(&self) {
    self.inner.edit_settings();
  }

  /// Clears dirty settings and optionally switches to the deferred guild.
  #[must_use]
  pub fn save_or_discard_settings(&self, proceed_pending: bool) -> Option<String> {
    self.inner.save_or_discard_settings(proceed_pending)
  }

  /// Advances `catalog_epoch` before starting a fresh catalog fetch.
  #[must_use]
  pub fn begin_catalog_load(&self) -> u64 {
    self.inner.begin_catalog_load()
  }

  /// Applies a fetched `CatalogPage` if `epoch` matches.
  #[must_use]
  pub fn apply_catalog_page(&self, epoch: u64, page: CatalogPage) -> bool {
    self.inner.apply_catalog_page(epoch, page.into())
  }

  /// Marks `epoch` as loaded without replacing an external catalog store.
  #[must_use]
  pub fn mark_catalog_loaded(&self, epoch: u64) -> bool {
    self.inner.mark_catalog_loaded(epoch)
  }

  /// Toggles selection of `id` up to the 12-item batch cap.
  #[must_use]
  pub fn toggle_select(&self, id: String) -> bool {
    self.inner.toggle_select(&id)
  }

  /// Applies batch emote changes, retaining only failed IDs in `selected_ids`.
  #[must_use]
  pub fn apply_batch_result(&self, results: Vec<EmoteChange>) -> BatchSummary {
    let core_results: Vec<CoreEmoteChange> = results.into_iter().map(Into::into).collect();
    self.inner.apply_batch_result(&core_results).into()
  }
}

// ---------------------------------------------------------------------------
// Exported Guess Functions & Handle
// ---------------------------------------------------------------------------

/// Truncates `typed` to `hint`'s Unicode scalar count during `round`.
#[uniffi::export]
#[must_use]
pub fn limited_guess(phase: Option<GamePhase>, hint: Option<String>, typed: String) -> String {
  bridge::limited_guess_bridge(phase.map(Into::into), hint.as_deref(), &typed)
}

/// Formats `hint` with spaces between Unicode scalars.
#[uniffi::export]
#[must_use]
pub fn format_hint_slots(hint: Option<String>) -> String {
  bridge::format_hint_slots_bridge(hint.as_deref())
}

/// Returns `true` when `snapshot` is in an active match phase.
#[uniffi::export]
#[must_use]
pub fn game_snapshot_is_playing(snapshot: GameSnapshot) -> bool {
  let core: CoreGameSnapshot = snapshot.into();
  bridge::snapshot_is_playing(&core)
}

/// Evaluates the final match outcome for `snapshot`.
#[uniffi::export]
#[must_use]
pub fn game_snapshot_match_result(snapshot: GameSnapshot) -> Option<MatchResult> {
  let core: CoreGameSnapshot = snapshot.into();
  bridge::snapshot_match_result(&core).map(Into::into)
}

/// Returns the 1-based rank of `player_id` in `snapshot`, or `None` if absent.
#[uniffi::export]
#[must_use]
pub fn game_snapshot_rank_of(snapshot: GameSnapshot, player_id: String) -> Option<u32> {
  let core: CoreGameSnapshot = snapshot.into();
  bridge::snapshot_rank_of(&core, &player_id)
}

/// Computes the Guess image blur radius for `remaining_secs` out of `round_secs`.
#[uniffi::export]
#[must_use]
pub fn game_snapshot_blur_radius(remaining_secs: f64, round_secs: f64) -> f64 {
  bridge::guess_blur_radius(remaining_secs, round_secs)
}

/// Computes the automatic reconnect delay in milliseconds for `step` given `max_auto_reconnect`.
#[uniffi::export]
#[must_use]
pub fn reconnect_delay_ms(step: u32, max_auto_reconnect: u32) -> Option<u64> {
  bridge::guess_reconnect_delay_ms(step, max_auto_reconnect)
}

/// Thread-safe `UniFFI` handle for `GuessState`.
#[derive(Debug, Default, uniffi::Object)]
pub struct GuessStateHandle {
  inner: GuessStateBridge,
}

#[uniffi::export]
impl GuessStateHandle {
  /// Creates an idle Guess state machine with up to `max_auto_reconnect` retries.
  #[uniffi::constructor]
  #[must_use]
  pub fn new(max_auto_reconnect: u32) -> Self {
    Self {
      inner: GuessStateBridge::new(max_auto_reconnect),
    }
  }

  /// Returns the current connection generation.
  #[must_use]
  pub fn generation(&self) -> u64 {
    self.inner.generation()
  }

  /// Returns `true` when connected and joined.
  #[must_use]
  pub fn connected(&self) -> bool {
    self.inner.connected()
  }

  /// Returns the active or connecting room identifier, if any.
  #[must_use]
  pub fn room(&self) -> Option<String> {
    self.inner.room()
  }

  /// Returns the latest room snapshot, if any.
  #[must_use]
  pub fn snapshot(&self) -> Option<GameSnapshot> {
    self.inner.snapshot().map(Into::into)
  }

  /// Returns the signed-in user ID for the active room, if known.
  #[must_use]
  pub fn user_id(&self) -> Option<String> {
    self.inner.user_id()
  }

  /// Returns the current draft guess text.
  #[must_use]
  pub fn draft(&self) -> String {
    self.inner.draft()
  }

  /// Returns `true` if the last guess in the active round was rejected.
  #[must_use]
  pub fn was_wrong(&self) -> bool {
    self.inner.was_wrong()
  }

  /// Returns the latest terminal notice, if any.
  #[must_use]
  pub fn notice(&self) -> Option<String> {
    self.inner.notice()
  }

  /// Returns the current automatic reconnect attempt count.
  #[must_use]
  pub fn reconnect_attempt(&self) -> u32 {
    self.inner.reconnect_attempt()
  }

  /// Returns the configured maximum number of automatic reconnects.
  #[must_use]
  pub fn max_auto_reconnect(&self) -> u32 {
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

  /// Starts joining `room` and returns emitted [`GuessEffect`] items.
  #[must_use]
  pub fn begin_join(&self, room: String) -> Vec<GuessEffect> {
    self
      .inner
      .begin_join(room)
      .into_iter()
      .map(Into::into)
      .collect()
  }

  /// Handles an initial join failure before the socket ever joined.
  #[must_use]
  pub fn join_failed(&self, msg: String) -> Option<u64> {
    self.inner.join_failed(msg)
  }

  /// Marks the room connection as open and joined.
  pub fn joined(&self, room: String, user_id: Option<String>) {
    self.inner.joined(room, user_id);
  }

  /// Applies an incoming [`GameMessage`] for `generation`.
  #[must_use]
  pub fn on_message(&self, generation: u64, msg: GameMessage) -> Vec<GuessEffect> {
    self
      .inner
      .on_message(generation, msg.into())
      .into_iter()
      .map(Into::into)
      .collect()
  }

  /// Updates the draft guess, truncating to the active round's hint length.
  pub fn set_draft(&self, text: String) {
    self.inner.set_draft(&text);
  }

  /// Validates and consumes the current draft for submission.
  #[must_use]
  pub fn prepare_submit(&self) -> Option<String> {
    self.inner.prepare_submit()
  }

  /// Handles an unexpected socket disconnect for `generation`.
  #[must_use]
  pub fn on_disconnect(&self, generation: u64, reason: String) -> Option<u64> {
    self.inner.on_disconnect(generation, reason)
  }

  /// Returns `true` when an automatic reconnect timer firing should trigger a rejoin.
  #[must_use]
  pub fn retry_timer(&self) -> bool {
    self.inner.retry_timer()
  }

  /// Leaves the room and returns emitted [`GuessEffect`] items.
  #[must_use]
  pub fn leave(&self) -> Vec<GuessEffect> {
    self.inner.leave().into_iter().map(Into::into).collect()
  }
}
