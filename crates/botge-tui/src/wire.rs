//! Wire types for `/app/v1` and 7TV v4 GraphQL discovery.

use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};
use serde_json::Value;
use url::Url;

/// Maximum number of emotes accepted in a single `/app/v1/emotes/batch` call.
pub const MAX_BATCH_EMOTES: usize = 12;
/// Number of emotes requested per 7TV discovery page.
pub const DISCOVERY_PAGE_SIZE: u32 = 24;
/// Maximum number of characters allowed in a discovered emote display name.
const MAX_EMOTE_NAME_CHARS: usize = 80;
/// Maximum number of tags kept per discovered emote.
const MAX_EMOTE_TAGS: usize = 32;
/// 7TV GraphQL query for public emote discovery.
const DISCOVERY_QUERY: &str = "query Discover($query: String, $page: Int!, $perPage: Int!, $sort: Sort!, $filters: Filters, $tags: Tags) { emotes { search(query: $query, page: $page, perPage: $perPage, sort: $sort, filters: $filters, tags: $tags) { pageCount items { id defaultName tags flags { animated nsfw private publicListed defaultZeroWidth } images { url } } } } }";
/// Allowed image formats in preference order when choosing discovery thumbnails.
const DISCOVERY_FORMATS: [&str; 4] = ["webp", "avif", "png", "gif"];
/// Preference order for catalog tile sizes.
const TILE_SIZES: [&str; 4] = ["2x", "1x", "3x", "4x"];
/// Preference order for preview sizes.
const PREVIEW_SIZES: [&str; 4] = ["4x", "3x", "2x", "1x"];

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
  pub message: String,
  /// Combined guild feed and individual emote entries.
  pub emotes: Vec<CatalogEmote>,
  /// Whether the caller may add or remove guild emotes.
  pub can_manage_emotes: bool,
  /// Whether the caller may compose discovery emotes (retained for wire parity).
  pub can_compose_discovery: bool,
}

/// One emote entry returned by `/app/v1/catalog`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct CatalogEmote {
  /// Provider display name.
  pub name: String,
  /// Provider label (always `7TV`).
  pub source: String,
  /// Relative `/7tv-cdn/...` path for tile rendering.
  pub image: String,
  /// Optional higher-resolution preview path.
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub preview: Option<String>,
  /// Whether the emote is animated.
  pub animated: bool,
  /// Whether the emote is a zero-width overlay emote.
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
  /// Optional compose token for wire compatibility.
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
  pub added: bool,
}

/// Response from `POST /app/v1/emotes/remove`.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct RemoveEmoteResponse {
  /// Confirmation message.
  pub message: String,
  /// Whether the emote was removed.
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

/// Error body returned by `/app/v1` endpoints.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct ApiErrorBody {
  /// Safe error message returned by Botge.
  pub message: String,
  /// Optional machine-readable code (for example `oauth_expired`).
  #[serde(default)]
  pub code: Option<String>,
}

/// Public 7TV ranking mode.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DiscoveryMode {
  /// Weekly trending emotes.
  Trending,
  /// All-time top emotes.
  Top,
}

/// Motion filter for catalog and discovery views.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum MotionFilter {
  /// Show both animated and static emotes.
  #[default]
  Any,
  /// Show only animated emotes.
  Animated,
  /// Show only static emotes.
  Static,
}

impl MotionFilter {
  /// Advances to the next motion filter value.
  #[must_use]
  pub const fn next(self) -> Self {
    match self {
      Self::Any => Self::Animated,
      Self::Animated => Self::Static,
      Self::Static => Self::Any,
    }
  }

  /// Short display label for the filter bar.
  #[must_use]
  pub const fn label(self) -> &'static str {
    match self {
      Self::Any => "Any",
      Self::Animated => "Animated",
      Self::Static => "Static",
    }
  }
}

/// Overlay (zero-width) filter for catalog and discovery views.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum OverlayFilter {
  /// Show both overlaying and base emotes.
  #[default]
  Any,
  /// Show only zero-width overlaying emotes.
  Overlaying,
  /// Show only standard base emotes.
  Regular,
}

impl OverlayFilter {
  /// Advances to the next overlay filter value.
  #[must_use]
  pub const fn next(self) -> Self {
    match self {
      Self::Any => Self::Overlaying,
      Self::Overlaying => Self::Regular,
      Self::Regular => Self::Any,
    }
  }

  /// Short display label for the filter bar.
  #[must_use]
  pub const fn label(self) -> &'static str {
    match self {
      Self::Any => "Any",
      Self::Overlaying => "Overlay",
      Self::Regular => "Base",
    }
  }
}

/// Search and filter settings applied to catalog tabs and 7TV discovery.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct EmoteFilter {
  /// Free-text search query.
  pub query: String,
  /// Comma-separated tag filter input.
  pub tags_input: String,
  /// Motion filter selection.
  pub motion: MotionFilter,
  /// Overlay filter selection.
  pub overlay: OverlayFilter,
}

impl EmoteFilter {
  /// Splits `tags_input` into trimmed non-empty tag terms.
  #[must_use]
  pub fn tag_terms(&self) -> Vec<String> {
    self
      .tags_input
      .split(',')
      .map(str::trim)
      .filter(|tag| !tag.is_empty())
      .map(str::to_owned)
      .collect()
  }

  /// Tests whether a catalog emote matches all active filter criteria.
  #[must_use]
  pub fn matches(&self, emote: &CatalogEmote) -> bool {
    let query = self.query.trim().to_ascii_lowercase();
    if !query.is_empty() && !emote.name.to_ascii_lowercase().contains(&query) {
      return false;
    }
    match self.motion {
      MotionFilter::Animated if !emote.animated => return false,
      MotionFilter::Static if emote.animated => return false,
      MotionFilter::Any | MotionFilter::Animated | MotionFilter::Static => {}
    }
    match self.overlay {
      OverlayFilter::Overlaying if !emote.overlaying => return false,
      OverlayFilter::Regular if emote.overlaying => return false,
      OverlayFilter::Any | OverlayFilter::Overlaying | OverlayFilter::Regular => {}
    }
    let terms = self.tag_terms();
    terms.iter().all(|term| {
      let needle = term.to_ascii_lowercase();
      emote
        .tags
        .iter()
        .any(|tag| tag.to_ascii_lowercase().contains(&needle))
    })
  }
}

/// One validated emote returned from 7TV discovery.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct DiscoveryEmote {
  /// 7TV emote ID.
  pub id: String,
  /// Display name.
  pub name: String,
  /// Relative `/7tv-cdn/...` thumbnail path.
  pub image: String,
  /// Optional distinct higher-resolution preview path.
  pub preview: Option<String>,
  /// Whether the emote is animated.
  pub animated: bool,
  /// Whether the emote is zero-width overlaying.
  pub overlay: bool,
  /// Trimmed deduplicated tags.
  pub tags: Vec<String>,
}

impl From<DiscoveryEmote> for CatalogEmote {
  fn from(emote: DiscoveryEmote) -> Self {
    Self {
      name: emote.name,
      source: "7TV".to_owned(),
      image: emote.image,
      preview: emote.preview,
      animated: emote.animated,
      overlaying: emote.overlay,
      tags: emote.tags,
      added: false,
      seven_tv_id: Some(emote.id),
      compose_token: None,
    }
  }
}

/// Parsed page of public 7TV emotes.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct DiscoveryPage {
  /// Total number of pages reported by 7TV.
  pub page_count: u32,
  /// Accepted safe emotes from this page.
  pub emotes: Vec<DiscoveryEmote>,
}

/// Validates a 7TV emote or set ID (24 hex chars or 26 ASCII alphanumeric chars).
#[must_use]
pub fn is_valid_seventv_id(id: &str) -> bool {
  match id.len() {
    24 => id.bytes().all(|byte| byte.is_ascii_hexdigit()),
    26 => id.bytes().all(|byte| byte.is_ascii_alphanumeric()),
    _ => false,
  }
}

/// Normalizes a border hex color input to uppercase `RRGGBB` or empty string.
///
/// # Errors
///
/// Returns an error unless trimming and removing an optional leading `#` yields either an empty
/// string or exactly six ASCII hexadecimal digits.
pub fn normalize_border_hex(raw: &str) -> Result<String, &'static str> {
  let trimmed = raw.trim();
  let hex = trimmed.strip_prefix('#').unwrap_or(trimmed);
  if hex.is_empty() {
    return Ok(String::new());
  }
  if hex.len() == 6 && hex.bytes().all(|byte| byte.is_ascii_hexdigit()) {
    return Ok(hex.to_ascii_uppercase());
  }
  Err("Enter a six-digit hex color or leave it blank.")
}

/// Converts a catalog image path (`/7tv-cdn/...`) into a downloadable CDN URL.
///
/// Animated 7TV emotes request `.gif` and static emotes request `.png` so pure-Rust decoding stays
/// uniform and reliable.
#[must_use]
pub fn emote_image_url(path: &str, animated: bool) -> Option<Url> {
  if !path.starts_with("/7tv-cdn/") || path.contains('\\') || path.contains("..") {
    return None;
  }
  let (file, query) = path.find('?').map_or((path, ""), |idx| path.split_at(idx));
  let rest = file.strip_prefix("/7tv-cdn/")?;
  if rest.is_empty() || rest.chars().any(char::is_whitespace) {
    return None;
  }
  let lower = rest.to_ascii_lowercase();
  if std::path::Path::new(&lower)
    .extension()
    .is_some_and(|ext| ext.eq_ignore_ascii_case("avif"))
  {
    return None;
  }
  let dot = rest.rfind('.');
  let slash = rest.rfind('/');
  let stem = match (dot, slash) {
    (Some(dot_idx), Some(slash_idx)) if dot_idx > slash_idx => rest.split_at(dot_idx).0,
    (Some(dot_idx), None) => rest.split_at(dot_idx).0,
    _ => rest,
  };
  let ext = if animated { "gif" } else { "png" };
  let url = Url::parse(&format!("https://cdn.7tv.app/{stem}.{ext}{query}")).ok()?;
  (url.host_str() == Some("cdn.7tv.app")).then_some(url)
}

/// Builds the JSON GraphQL request payload for one 7TV discovery page.
#[must_use]
pub fn build_discovery_request(mode: DiscoveryMode, page: u32, filter: &EmoteFilter) -> Value {
  let sort_by = match mode {
    DiscoveryMode::Trending => "TRENDING_WEEKLY",
    DiscoveryMode::Top => "TOP_ALL_TIME",
  };
  let animated = match filter.motion {
    MotionFilter::Any => Value::Null,
    MotionFilter::Animated => Value::Bool(true),
    MotionFilter::Static => Value::Bool(false),
  };
  let default_zero_width = match filter.overlay {
    OverlayFilter::Any => Value::Null,
    OverlayFilter::Overlaying => Value::Bool(true),
    OverlayFilter::Regular => Value::Bool(false),
  };
  let terms = filter.tag_terms();
  let tags = if terms.is_empty() {
    Value::Null
  } else {
    serde_json::json!({ "match": "ALL", "tags": terms })
  };
  serde_json::json!({
    "query": DISCOVERY_QUERY,
    "variables": {
      "query": filter.query.trim(),
      "page": page,
      "perPage": DISCOVERY_PAGE_SIZE,
      "sort": { "sortBy": sort_by, "order": "DESCENDING" },
      "filters": {
        "nsfw": false,
        "animated": animated,
        "defaultZeroWidth": default_zero_width
      },
      "tags": tags
    }
  })
}

/// Parses a 7TV v4 GraphQL discovery response and drops unsafe or malformed entries.
///
/// # Errors
///
/// Returns an error when the JSON document is malformed, reports GraphQL errors, or omits the
/// `pageCount`/`items` fields.
pub fn parse_seventv_page(raw: &str) -> Result<DiscoveryPage, &'static str> {
  let root: Value = serde_json::from_str(raw).map_err(|_err| "Malformed 7TV response.")?;
  let object = root.as_object().ok_or("Malformed 7TV response.")?;
  if object.contains_key("errors") {
    return Err("7TV returned an error response.");
  }
  let search = root
    .get("data")
    .and_then(|value| value.get("emotes"))
    .and_then(|value| value.get("search"))
    .and_then(Value::as_object)
    .ok_or("Malformed 7TV response.")?;
  let page_count_raw = search
    .get("pageCount")
    .and_then(Value::as_u64)
    .ok_or("Malformed 7TV response.")?;
  let page_count = u32::try_from(page_count_raw).map_err(|_err| "Malformed 7TV response.")?;
  let items = search
    .get("items")
    .and_then(Value::as_array)
    .ok_or("Malformed 7TV response.")?;
  let emotes = items.iter().filter_map(parse_discovery_item).collect();
  Ok(DiscoveryPage { page_count, emotes })
}

/// Validates and extracts a single 7TV search item.
fn parse_discovery_item(item: &Value) -> Option<DiscoveryEmote> {
  let obj = item.as_object()?;
  let id = obj.get("id")?.as_str()?;
  if !is_valid_seventv_id(id) {
    return None;
  }
  let name = obj.get("defaultName")?.as_str()?;
  if !is_acceptable_name(name) {
    return None;
  }
  let flags = obj.get("flags")?.as_object()?;
  if flags.get("nsfw")?.as_bool()?
    || flags.get("private")?.as_bool()?
    || !flags.get("publicListed")?.as_bool()?
  {
    return None;
  }
  let animated = flags.get("animated")?.as_bool()?;
  let overlay = flags
    .get("defaultZeroWidth")
    .and_then(Value::as_bool)
    .unwrap_or(false);
  let urls: BTreeSet<&str> = obj
    .get("images")
    .and_then(Value::as_array)
    .into_iter()
    .flatten()
    .filter_map(|entry| entry.get("url").and_then(Value::as_str))
    .collect();
  let image = pick_image_path(&urls, id, TILE_SIZES)?;
  let preview = pick_image_path(&urls, id, PREVIEW_SIZES).filter(|candidate| candidate != &image);
  let tags = read_discovery_tags(obj.get("tags"));
  Some(DiscoveryEmote {
    id: id.to_owned(),
    name: name.to_owned(),
    image,
    preview,
    animated,
    overlay,
    tags,
  })
}

/// Checks whether a discovered emote display name is non-blank, bounded, and control-free.
fn is_acceptable_name(name: &str) -> bool {
  !name.trim().is_empty()
    && name.chars().count() <= MAX_EMOTE_NAME_CHARS
    && !name.chars().any(char::is_control)
}

/// Extracts up to `MAX_EMOTE_TAGS` trimmed, deduplicated string tags.
fn read_discovery_tags(raw: Option<&Value>) -> Vec<String> {
  let mut tags = Vec::new();
  let Some(items) = raw.and_then(Value::as_array) else {
    return tags;
  };
  for entry in items {
    let Some(value) = entry.as_str() else {
      continue;
    };
    let trimmed = value.trim();
    if trimmed.is_empty() || tags.len() >= MAX_EMOTE_TAGS {
      continue;
    }
    if !tags.iter().any(|existing: &String| existing == trimmed) {
      tags.push(trimmed.to_owned());
    }
  }
  tags
}

/// Chooses the first allowed CDN image URL matching the preferred size and format order.
fn pick_image_path(urls: &BTreeSet<&str>, id: &str, sizes: [&str; 4]) -> Option<String> {
  for size in sizes {
    for format in DISCOVERY_FORMATS {
      let path = format!("/emote/{id}/{size}.{format}");
      let full = format!("https://cdn.7tv.app{path}");
      if urls.contains(full.as_str()) {
        return Some(format!("/7tv-cdn{path}"));
      }
    }
  }
  None
}

#[cfg(test)]
mod tests;
