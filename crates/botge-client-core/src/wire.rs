//! Wire contracts and error mapping for Botge's `/app/v1` HTTP and WebSocket APIs.

use std::fmt;

use serde::{Deserialize, Deserializer, Serialize};

/// Maximum number of emotes accepted in a single `/app/v1/emotes/batch` call.
pub const MAX_BATCH_EMOTES: usize = 12;
/// Number of emotes requested per 7TV discovery page.
pub const DISCOVERY_PAGE_SIZE: u32 = 24;
/// Longest guess accepted by the server, in UTF-8 bytes.
pub const MAX_GUESS_BYTES: usize = 200;
/// Default early-renewal margin before access token expiration (seconds).
pub const OAUTH_EXPIRY_MARGIN_SECS: u64 = 30;

/// Response from `POST /botge-api/auth` (Discord Activity token exchange).
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct AccessToken {
  /// Bearer token returned for authenticated Activity requests.
  pub access_token: String,
  /// Lifetime in seconds.
  pub expires_in: u64,
}

/// Request body carrying only a guild ID.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct GuildRequest {
  /// Target Discord guild ID.
  pub guild_id: String,
}

/// Response from `POST /app/v1/guilds`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct GuildsResponse {
  /// Servers shared between the authenticated user and Botge.
  pub guilds: Vec<SharedGuild>,
}

/// One shared Discord server returned by `POST /app/v1/guilds`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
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

/// Response from `POST /app/v1/catalog`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct CatalogPage {
  /// Status message returned by the API.
  #[serde(default)]
  pub message: String,
  /// Combined guild feed and individual emote entries.
  pub emotes: Vec<CatalogEmote>,
  /// Whether the caller may add or remove guild emotes.
  pub can_manage_emotes: bool,
  /// Whether the caller may compose discovery emotes.
  pub can_compose_discovery: bool,
}

/// One emote entry returned by `/app/v1/catalog`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct CatalogEmote {
  /// Provider display name.
  pub name: String,
  /// Provider label (for example `7TV`).
  pub source: String,
  /// Relative `/7tv-cdn/...` path for tile rendering.
  pub image: String,
  /// Optional higher-resolution preview path.
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub preview: Option<String>,
  /// Whether the emote is animated.
  pub animated: bool,
  /// Whether the emote is a zero-width overlay emote.
  #[serde(default, alias = "zeroWidth")]
  pub overlaying: bool,
  /// Provider tags attached to the emote.
  #[serde(default)]
  pub tags: Vec<String>,
  /// Whether this entry is an individual guild addition (removable).
  #[serde(default)]
  pub added: bool,
  /// Canonical 7TV emote identifier.
  #[serde(rename = "sevenTVId", default, skip_serializing_if = "Option::is_none")]
  pub seven_tv_id: Option<String>,
  /// Optional compose token for `/emote-compose`.
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub compose_token: Option<String>,
}

/// Request body for `POST /app/v1/emotes` and `POST /app/v1/emotes/remove`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ChangeEmoteRequest {
  /// Target guild ID.
  pub guild_id: String,
  /// 7TV emote ID to add or remove.
  pub emote_id: String,
}

/// Response from `POST /app/v1/emotes`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct AddEmoteResponse {
  /// Confirmation message.
  pub message: String,
  /// Whether the emote was added.
  #[serde(default)]
  pub added: bool,
}

/// Response from `POST /app/v1/emotes/remove`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct RemoveEmoteResponse {
  /// Confirmation message.
  pub message: String,
  /// Whether the emote was removed.
  #[serde(default)]
  pub removed: bool,
}

/// Batch mutation action for `POST /app/v1/emotes/batch`.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum EmoteAction {
  /// Add each specified emote to the guild.
  Add,
  /// Remove each specified emote from the guild.
  Remove,
}

/// Request body for `POST /app/v1/emotes/batch`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ChangeEmotesRequest {
  /// Target guild ID.
  pub guild_id: String,
  /// Action to apply to every ID.
  pub action: EmoteAction,
  /// One to twelve distinct 7TV emote IDs.
  pub emote_ids: Vec<String>,
}

/// Per-item outcome returned from `POST /app/v1/emotes/batch`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EmoteChange {
  /// 7TV emote ID for this result.
  pub emote_id: String,
  /// Whether the operation succeeded.
  pub ok: bool,
  /// User-facing status or error message.
  pub message: String,
}

/// Voice settings persisted per guild.
#[derive(Clone, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct VoiceSettings {
  /// Selected Discord voice channel ID, or `None` when cleared.
  pub channel_id: Option<String>,
  /// Whether Botge updates the voice channel status.
  pub status_enabled: bool,
  /// Optional status emoji displayed while connected.
  pub status_emoji: Option<String>,
}

/// Joinable Discord voice channel choice.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct VoiceChannel {
  /// Channel snowflake ID.
  pub id: String,
  /// Channel display name.
  pub name: String,
}

/// Response from `POST /app/v1/settings` and `POST /app/v1/settings/voice`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct VoiceSettingsResponse {
  /// Current saved voice settings.
  pub voice: VoiceSettings,
  /// Live voice channels Botge can join.
  pub channels: Vec<VoiceChannel>,
}

/// Request body for `POST /app/v1/settings/voice`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct SaveVoiceSettingsRequest {
  /// Target guild ID.
  pub guild_id: String,
  /// Replacement voice settings.
  pub voice: VoiceSettings,
}

/// Guild role choice for emote manager permissions.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct GuildRole {
  /// Role snowflake ID.
  pub id: String,
  /// Role display name.
  pub name: String,
}

/// Guild emote policy settings without role picker choices.
#[derive(Clone, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct GuildEmotesPayload {
  /// Optional 7TV emote set ID feeding the guild catalog.
  pub seven_tv_set: Option<String>,
  /// Whether all guild members may manage individual additions.
  pub allow_everyone: bool,
  /// Role IDs permitted to manage additions when `allow_everyone` is false.
  pub allowed_roles: Vec<String>,
}

/// Response from `POST /app/v1/settings/emotes/read` and `POST /app/v1/settings/emotes`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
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

/// Request body for `POST /app/v1/settings/emotes`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct SaveEmoteSettingsRequest {
  /// Target guild ID.
  pub guild_id: String,
  /// Replacement emote policy.
  pub emotes: GuildEmotesPayload,
}

/// Response from `POST /app/v1/settings/border/read` and `POST /app/v1/settings/border`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct BorderResponse {
  /// Six-digit uppercase RGB hex string without `#`, or empty when cleared.
  pub color: String,
}

/// Request body for `POST /app/v1/settings/border`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct SaveBorderRequest {
  /// Guild context ID (border preference itself belongs to the user).
  pub guild_id: String,
  /// Six-digit hex color (optional `#`), or empty string to clear.
  pub color: String,
}

/// Action recorded for one catalog revision.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(
  tag = "type",
  rename_all = "camelCase",
  rename_all_fields = "camelCase"
)]
pub enum CatalogEdit {
  /// Initial snapshot recorded before revision history began.
  Baseline,
  /// An emote was added.
  Added {
    /// Added 7TV emote ID.
    #[serde(default)]
    emote_id: String,
    /// Emote name at the time of addition.
    name: String,
  },
  /// An emote was removed.
  Removed {
    /// Removed 7TV emote ID.
    #[serde(default)]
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
  #[serde(other)]
  Unknown,
}

/// Metadata entry for one saved catalog revision.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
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

/// Response from `POST /app/v1/catalog/history`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct CatalogHistoryResponse {
  /// Current revision number used as `expected_revision` on restore.
  pub current_revision: u64,
  /// Saved revisions, newest first.
  pub revisions: Vec<CatalogRevision>,
}

/// Request body for `POST /app/v1/catalog/history/preview`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct PreviewRevisionRequest {
  /// Target guild ID.
  pub guild_id: String,
  /// Revision number to preview.
  pub revision: u64,
}

/// Response from `POST /app/v1/catalog/history/preview`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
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

/// Request body for `POST /app/v1/catalog/history/restore`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ConfirmRestoreRequest {
  /// Target guild ID.
  pub guild_id: String,
  /// Revision number to restore.
  pub revision: u64,
  /// Current revision observed during preview.
  pub expected_revision: u64,
}

/// Response from `POST /app/v1/catalog/history/restore`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct RestoredCatalogResponse {
  /// New current revision number after restore commits.
  pub current_revision: u64,
}

/// Response from `POST /app/v1/catalog/watch`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct WatchTicket {
  /// One-use ticket presented over `/app/v1/catalog/ws`.
  pub ticket: String,
}

/// First message sent over `/app/v1/catalog/ws`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "type", rename_all = "lowercase")]
pub enum WatchCommand {
  /// Redeems a watch ticket.
  Watch {
    /// One-use ticket from `/app/v1/catalog/watch`.
    ticket: String,
  },
}

/// Messages received from `/app/v1/catalog/ws`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "type", rename_all = "lowercase")]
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

/// Request body for `POST /app/v1/game/join`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct JoinGameRequest {
  /// Target guild ID.
  pub guild_id: String,
  /// Room instance ID (`app-<code>` for apps or Activity instance ID).
  pub instance_id: String,
}

/// Response from `POST /app/v1/game/join`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct GameTicket {
  /// One-use ticket presented over `/app/v1/game/ws`.
  pub ticket: String,
  /// Signed-in user's Discord account ID.
  pub user_id: String,
}

/// Phase of a multiplayer Guess match.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "lowercase")]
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

/// One player's scoreboard row in a Guess room.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct GameScore {
  /// Player Discord account ID.
  pub id: String,
  /// Current match score.
  pub score: u64,
}

/// One recent wrong guess broadcast to the room.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct SharedGuess {
  /// Guessing player's Discord account ID.
  pub id: String,
  /// Guess text.
  pub text: String,
}

/// Deserializes an optional integer millisecond value, clamping negative values to `0`.
///
/// # Errors
///
/// Returns a serde error if the JSON value is neither `null` nor an integer.
fn deserialize_clamped_opt_ms<'de, D>(deserializer: D) -> Result<Option<u64>, D::Error>
where
  D: Deserializer<'de>,
{
  let value = Option::<i64>::deserialize(deserializer)?;
  Ok(value.map(|ms| u64::try_from(ms.max(0)).unwrap_or(0)))
}

/// Snapshot of a Guess room received in a `state` message.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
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
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub image: Option<String>,
  /// Milliseconds remaining in the current phase, clamped to `>= 0`.
  #[serde(
    default,
    skip_serializing_if = "Option::is_none",
    deserialize_with = "deserialize_clamped_opt_ms"
  )]
  pub remaining_ms: Option<u64>,
  /// Masked emote name with underscores for hidden letters during `Round`.
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub hint: Option<String>,
  /// Revealed emote name during `Reveal`.
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub answer: Option<String>,
  /// Winning player ID for the round during `Reveal`.
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub winner: Option<String>,
  /// Points awarded to `winner` during `Reveal`.
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub points: Option<u64>,
  /// Players sorted descending by score.
  pub players: Vec<GameScore>,
  /// Recent wrong guesses in the active round.
  #[serde(default)]
  pub guesses: Vec<SharedGuess>,
  /// Optional room notice (such as why a match could not start).
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub notice: Option<String>,
}

/// Client command sent over `/app/v1/game/ws`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "type", rename_all = "lowercase")]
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
    /// Guess text (<= 200 UTF-8 bytes).
    text: String,
  },
}

/// Server message received over `/app/v1/game/ws`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "type", rename_all = "lowercase")]
pub enum GameMessage {
  /// Updated room snapshot.
  State {
    /// Room snapshot.
    state: Box<GameSnapshot>,
  },
  /// Latest guess did not match the round's answer.
  Wrong,
  /// Room error before closing the connection.
  Error {
    /// User-facing reason.
    message: String,
  },
}

/// Error body returned by `/app/v1` endpoints.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct ApiErrorBody {
  /// Safe error message returned by Botge.
  pub message: String,
  /// Optional machine-readable code (for example `oauth_expired`).
  #[serde(default)]
  pub code: Option<String>,
}

/// Normalized error category shared across Botge companion clients.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ApiErrorKind {
  /// Bearer token expired or was rejected (`code == "oauth_expired"` or HTTP 401).
  #[serde(rename = "oauth_expired")]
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

/// Typed `/app/v1` and 7TV API error.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ApiError {
  /// Categorized error kind.
  pub kind: ApiErrorKind,
  /// Concise user-facing error message.
  pub message: String,
}

impl ApiError {
  /// Creates an [`ApiError`] with the given `kind` and `message`.
  #[must_use]
  pub fn new(kind: ApiErrorKind, message: impl Into<String>) -> Self {
    Self {
      kind,
      message: message.into(),
    }
  }

  /// Returns `true` when renewing the OAuth token and retrying once may recover.
  #[must_use]
  pub const fn is_oauth_expired(&self) -> bool {
    matches!(self.kind, ApiErrorKind::OAuthExpired)
  }

  /// Returns the error kind.
  #[must_use]
  pub const fn kind(&self) -> ApiErrorKind {
    self.kind
  }

  /// Returns a concise user-facing error message.
  #[must_use]
  pub fn message(&self) -> &str {
    &self.message
  }
}

impl fmt::Display for ApiError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(&self.message)
  }
}

impl std::error::Error for ApiError {}

/// Maps a non-success HTTP status and optional JSON error body to [`ApiError`].
#[must_use]
pub fn map_http_error(status: u16, body: &[u8]) -> ApiError {
  let parsed = serde_json::from_slice::<ApiErrorBody>(body).ok();
  let code = parsed.as_ref().and_then(|err| err.code.as_deref());
  let message = parsed
    .as_ref()
    .map(|err| err.message.clone())
    .filter(|text| !text.trim().is_empty())
    .unwrap_or_else(|| format!("Botge returned HTTP {status}."));

  if code == Some("oauth_expired") || status == 401 {
    return ApiError::new(ApiErrorKind::OAuthExpired, message);
  }
  let kind = match status {
    400 => ApiErrorKind::InvalidInput,
    403 => ApiErrorKind::Forbidden,
    404 => ApiErrorKind::NotFound,
    409 => ApiErrorKind::Conflict,
    429 => ApiErrorKind::RateLimited,
    500..=599 => ApiErrorKind::Unavailable,
    _ => ApiErrorKind::Malformed,
  };
  ApiError::new(kind, message)
}
