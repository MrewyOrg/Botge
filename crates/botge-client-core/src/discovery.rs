//! 7TV v4 GraphQL discovery, catalog snapshot validation, filtering, and discovery cache.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::{
  validation::{CdnUrlPolicy, is_compose_token, is_valid_seventv_id, resolve_cdn_image_url},
  wire::{CatalogEmote, CatalogPage, DISCOVERY_PAGE_SIZE},
};

/// Maximum number of Unicode scalars permitted in a discovered emote name.
const MAX_EMOTE_NAME_CHARS: usize = 80;
/// Maximum number of provider tags retained per emote.
const MAX_EMOTE_TAGS: usize = 32;
/// Maximum number of tag search terms evaluated when `max_tag_terms` is set to Activity cap.
pub const ACTIVITY_MAX_TAG_TERMS: usize = 12;
/// Maximum entries retained in [`DiscoveryCache`].
pub const MAX_DISCOVERY_CACHE_ENTRIES: usize = 32;
/// Default TTL for cached discovery pages in seconds.
pub const DISCOVERY_CACHE_TTL_SECS: u64 = 120;
/// 7TV v4 GraphQL query for public emote discovery.
const DISCOVERY_QUERY: &str = "query Discover($query: String, $page: Int!, $perPage: Int!, $sort: Sort!, $filters: Filters, $tags: Tags) { emotes { search(query: $query, page: $page, perPage: $perPage, sort: $sort, filters: $filters, tags: $tags) { pageCount items { id defaultName tags flags { animated nsfw private publicListed defaultZeroWidth } images { url } } } } }";
/// Allowed image formats in preference order when choosing discovery thumbnails.
const DISCOVERY_FORMATS: [&str; 4] = ["webp", "avif", "png", "gif"];
/// Preference order for catalog tile sizes.
const TILE_SIZES: [&str; 4] = ["2x", "1x", "3x", "4x"];
/// Preference order for preview sizes.
const PREVIEW_SIZES: [&str; 4] = ["4x", "3x", "2x", "1x"];

/// Public 7TV ranking mode.
#[derive(Clone, Copy, Debug, Deserialize, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum DiscoveryMode {
  /// Weekly trending emotes.
  Trending,
  /// All-time top emotes.
  Top,
}

/// Motion filter for catalog and discovery views.
#[derive(
  Clone, Copy, Debug, Default, Deserialize, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize,
)]
#[serde(rename_all = "lowercase")]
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
#[derive(
  Clone, Copy, Debug, Default, Deserialize, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize,
)]
#[serde(rename_all = "lowercase")]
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
#[derive(Clone, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EmoteFilter {
  /// Free-text search query.
  #[serde(default)]
  pub query: String,
  /// Comma-separated tag filter input.
  #[serde(default)]
  pub tags_input: String,
  /// Motion filter selection.
  #[serde(default)]
  pub motion: MotionFilter,
  /// Overlay filter selection.
  #[serde(default)]
  pub overlay: OverlayFilter,
  /// When true, matches only individually added guild emotes.
  #[serde(default)]
  pub added_only: bool,
  /// When true, tag terms also match synthetic labels (`source`, `Animated`/`Static`,
  /// `Overlaying`/`Regular`, `Added`).
  #[serde(default)]
  pub include_synthetic_tags: bool,
  /// Optional cap on comma-separated tag terms evaluated (`Some(12)` for Activity/native).
  #[serde(default)]
  pub max_tag_terms: Option<usize>,
}

impl EmoteFilter {
  /// Creates a filter configured with Activity/native synthetic-tag matching and a 12-term cap.
  #[must_use]
  pub fn with_synthetic_tags() -> Self {
    Self {
      include_synthetic_tags: true,
      max_tag_terms: Some(ACTIVITY_MAX_TAG_TERMS),
      ..Self::default()
    }
  }

  /// Splits `tags_input` into trimmed non-empty tag terms, honoring `max_tag_terms`.
  #[must_use]
  pub fn tag_terms(&self) -> Vec<String> {
    let iter = self
      .tags_input
      .split(',')
      .map(str::trim)
      .filter(|tag| !tag.is_empty())
      .map(str::to_owned);
    match self.max_tag_terms {
      Some(limit) => iter.take(limit).collect(),
      None => iter.collect(),
    }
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
    if self.added_only && !emote.added {
      return false;
    }
    let terms = self.tag_terms();
    if terms.is_empty() {
      return true;
    }
    let synthetic = self.include_synthetic_tags.then(|| synthetic_tags(emote));
    terms.iter().all(|term| {
      let needle = term.to_ascii_lowercase();
      let provider_match = emote
        .tags
        .iter()
        .any(|tag| tag.to_ascii_lowercase().contains(&needle));
      let synthetic_match = synthetic.as_ref().is_some_and(|labels| {
        labels
          .iter()
          .any(|label| label.to_ascii_lowercase().contains(&needle))
      });
      provider_match || synthetic_match
    })
  }
}

/// Returns built-in synthetic tag labels matching the Activity and native apps.
#[must_use]
pub fn synthetic_tags(emote: &CatalogEmote) -> Vec<&str> {
  let mut labels = Vec::with_capacity(4);
  labels.push(emote.source.as_str());
  labels.push(if emote.animated { "Animated" } else { "Static" });
  labels.push(if emote.overlaying {
    "Overlaying"
  } else {
    "Regular"
  });
  if emote.added {
    labels.push("Added");
  }
  labels
}

/// Origin prefix applied to parsed 7TV discovery thumbnail paths.
#[derive(Clone, Copy, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CdnOrigin {
  /// Rewrites URLs to `/7tv-cdn/...` (embedded Activity, TUI, extension, native).
  #[default]
  RelativeProxy,
  /// Keeps `https://cdn.7tv.app/...` (standalone web preview).
  AbsoluteCdn,
}

impl CdnOrigin {
  /// Returns the URL prefix prepended to `/emote/<id>/<size>.<fmt>`.
  #[must_use]
  pub const fn prefix(self) -> &'static str {
    match self {
      Self::RelativeProxy => "/7tv-cdn",
      Self::AbsoluteCdn => "https://cdn.7tv.app",
    }
  }
}

/// One validated emote returned from 7TV discovery.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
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
pub fn parse_seventv_page(raw: &str, origin: CdnOrigin) -> Result<DiscoveryPage, &'static str> {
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
  let emotes = items
    .iter()
    .filter_map(|item| parse_discovery_item(item, origin))
    .collect();
  Ok(DiscoveryPage { page_count, emotes })
}

/// Extracts up to `MAX_EMOTE_TAGS` trimmed, deduplicated string tags.
#[must_use]
pub fn read_discovery_tags(raw: Option<&Value>) -> Vec<String> {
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

fn parse_discovery_item(item: &Value, origin: CdnOrigin) -> Option<DiscoveryEmote> {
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
  let image = pick_image_path(&urls, id, TILE_SIZES, origin)?;
  let preview =
    pick_image_path(&urls, id, PREVIEW_SIZES, origin).filter(|candidate| candidate != &image);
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

fn is_acceptable_name(name: &str) -> bool {
  !name.trim().is_empty()
    && name.chars().count() <= MAX_EMOTE_NAME_CHARS
    && !name.chars().any(char::is_control)
}

fn pick_image_path(
  urls: &BTreeSet<&str>,
  id: &str,
  sizes: [&str; 4],
  origin: CdnOrigin,
) -> Option<String> {
  for size in sizes {
    for format in DISCOVERY_FORMATS {
      let path = format!("/emote/{id}/{size}.{format}");
      let full = format!("https://cdn.7tv.app{path}");
      if urls.contains(full.as_str()) {
        return Some(format!("{}{path}", origin.prefix()));
      }
    }
  }
  None
}

/// Validation mode for [`parse_catalog_snapshot`].
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CatalogParseMode {
  /// Validates bundled demo emotes (`emotes/<name>.(png|webp|gif|jpg|jpeg)`).
  Demo,
  /// Validates server `/app/v1/catalog` snapshots (`/7tv-cdn/...` paths, 7TV IDs, compose tokens).
  Server,
}

fn is_valid_demo_image(path: &str) -> bool {
  let Some(rest) = path.strip_prefix("emotes/") else {
    return false;
  };
  if rest.is_empty() || rest.contains('\\') || rest.contains("..") {
    return false;
  }
  let Some((stem, ext)) = rest.rsplit_once('.') else {
    return false;
  };
  let ext_ok = matches!(
    ext.to_ascii_lowercase().as_str(),
    "png" | "webp" | "gif" | "jpg" | "jpeg"
  );
  let stem_ok = !stem.is_empty()
    && stem.split('/').all(|seg| {
      !seg.is_empty()
        && seg
          .bytes()
          .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
    });
  ext_ok && stem_ok
}

fn is_valid_server_image(path: &str) -> bool {
  resolve_cdn_image_url(path, CdnUrlPolicy::PreserveExtension, false).is_some()
}

/// Validates and normalizes an array of catalog emote JSON objects.
///
/// # Errors
///
/// Returns an error if the JSON payload is not an array or any emote entry is invalid.
pub fn parse_catalog_snapshot(
  raw: &str,
  mode: CatalogParseMode,
) -> Result<Vec<CatalogEmote>, &'static str> {
  let value: Value =
    serde_json::from_str(raw).map_err(|_err| "Expected an emote catalog array.")?;
  parse_catalog_value(&value, mode)
}

/// Validates and normalizes a parsed JSON catalog array.
///
/// # Errors
///
/// Returns an error if `value` is not an array or any emote entry fails validation.
pub fn parse_catalog_value(
  value: &Value,
  mode: CatalogParseMode,
) -> Result<Vec<CatalogEmote>, &'static str> {
  let items = value.as_array().ok_or("Expected an emote catalog array.")?;
  items
    .iter()
    .map(|entry| parse_catalog_entry(entry, mode))
    .collect()
}

/// Validates and normalizes a single catalog emote JSON object.
///
/// # Errors
///
/// Returns an error when any required field is missing, malformed, or fails path/ID validation.
fn parse_catalog_entry(
  entry: &Value,
  mode: CatalogParseMode,
) -> Result<CatalogEmote, &'static str> {
  let obj = entry
    .as_object()
    .ok_or("Expected an emote catalog entry.")?;
  let raw_name = obj
    .get("name")
    .and_then(Value::as_str)
    .ok_or("Invalid emote catalog entry.")?;
  let name = raw_name.trim();
  let raw_source = obj
    .get("source")
    .and_then(Value::as_str)
    .ok_or("Invalid emote catalog entry.")?;
  let source = raw_source.trim();
  let image = obj
    .get("image")
    .and_then(Value::as_str)
    .ok_or("Invalid emote catalog entry.")?;
  let animated = obj
    .get("animated")
    .and_then(Value::as_bool)
    .ok_or("Invalid emote catalog entry.")?;

  let image_ok = match mode {
    CatalogParseMode::Demo => is_valid_demo_image(image),
    CatalogParseMode::Server => is_valid_server_image(image),
  };
  if name.is_empty() || source.is_empty() || !image_ok {
    return Err("Invalid emote catalog entry.");
  }

  let preview = if mode == CatalogParseMode::Server {
    match obj.get("preview") {
      None | Some(Value::Null) => None,
      Some(Value::String(p)) if is_valid_server_image(p) => Some(p.clone()),
      Some(_) => return Err("Invalid emote catalog entry."),
    }
  } else {
    None
  };

  let added = match (mode, obj.get("added")) {
    (CatalogParseMode::Server, Some(Value::Bool(flag))) => *flag,
    (CatalogParseMode::Server, Some(_)) => return Err("Invalid emote catalog entry."),
    (CatalogParseMode::Server, None) | (CatalogParseMode::Demo, _) => false,
  };

  let overlaying = match obj.get("overlaying").or_else(|| obj.get("zeroWidth")) {
    None => false,
    Some(Value::Bool(flag)) => *flag,
    Some(_) => return Err("Invalid emote catalog entry."),
  };

  let seven_tv_id = if mode == CatalogParseMode::Server {
    match obj.get("sevenTVId") {
      None | Some(Value::Null) => None,
      Some(Value::String(id)) if source == "7TV" && is_valid_seventv_id(id) => Some(id.clone()),
      Some(_) => return Err("Invalid emote catalog entry."),
    }
  } else {
    None
  };

  let compose_token = if mode == CatalogParseMode::Server {
    match obj.get("composeToken") {
      None | Some(Value::Null) => None,
      Some(Value::String(tok)) if is_compose_token(tok) && tok == raw_name => Some(tok.clone()),
      Some(_) => return Err("Invalid emote catalog entry."),
    }
  } else {
    is_compose_token(name).then(|| name.to_owned())
  };

  let tags = read_discovery_tags(obj.get("tags"));

  Ok(CatalogEmote {
    name: name.to_owned(),
    source: source.to_owned(),
    image: image.to_owned(),
    preview,
    animated,
    overlaying,
    tags,
    added,
    seven_tv_id,
    compose_token,
  })
}

/// Validates a full `/app/v1/catalog` JSON payload.
///
/// # Errors
///
/// Returns the server's `message` (or a fallback message) if `emotes` is missing, or an entry
/// error if any emote entry is malformed.
pub fn parse_server_catalog(raw: &str) -> Result<CatalogPage, String> {
  let root: Value =
    serde_json::from_str(raw).map_err(|_err| "Could not load server emotes.".to_owned())?;
  let Some(obj) = root.as_object() else {
    return Err("Could not load server emotes.".to_owned());
  };
  let Some(emotes_val) = obj.get("emotes").filter(|v| v.is_array()) else {
    let msg = obj
      .get("message")
      .and_then(Value::as_str)
      .unwrap_or("Could not load server emotes.");
    return Err(msg.to_owned());
  };
  let emotes = parse_catalog_value(emotes_val, CatalogParseMode::Server).map_err(str::to_owned)?;
  let message = obj
    .get("message")
    .and_then(Value::as_str)
    .unwrap_or_default()
    .to_owned();
  let can_manage_emotes = obj
    .get("canManageEmotes")
    .and_then(Value::as_bool)
    .unwrap_or(false);
  let can_compose_discovery = obj
    .get("canComposeDiscovery")
    .and_then(Value::as_bool)
    .unwrap_or(false);
  Ok(CatalogPage {
    message,
    emotes,
    can_manage_emotes,
    can_compose_discovery,
  })
}

/// Applies the server catalog's `added` state and `compose_token` to discovery emotes.
#[must_use]
pub fn resolve_discovery_against_catalog(
  discovery: &[DiscoveryEmote],
  catalog: &[CatalogEmote],
  can_compose_discovery: bool,
) -> Vec<CatalogEmote> {
  let mut by_id: BTreeMap<&str, &CatalogEmote> = BTreeMap::new();
  for emote in catalog {
    if let Some(id) = emote.seven_tv_id.as_deref() {
      by_id.entry(id).or_insert(emote);
    }
  }
  discovery
    .iter()
    .map(|item| {
      let known = by_id.get(item.id.as_str()).copied();
      let compose_token = known
        .and_then(|entry| entry.compose_token.clone())
        .or_else(|| can_compose_discovery.then(|| format!("7tv:{}", item.id)));
      CatalogEmote {
        name: item.name.clone(),
        source: "7TV".to_owned(),
        image: item.image.clone(),
        preview: item.preview.clone(),
        animated: item.animated,
        overlaying: item.overlay,
        tags: item.tags.clone(),
        added: known.is_some_and(|entry| entry.added),
        seven_tv_id: Some(item.id.clone()),
        compose_token,
      }
    })
    .collect()
}

/// Cache key identifying one 7TV discovery query configuration.
#[derive(Clone, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct DiscoveryCacheKey {
  /// Ranking mode (`trending` or `top`).
  pub mode: DiscoveryMode,
  /// Trimmed search query.
  pub query: String,
  /// Trimmed comma-separated tag filter input.
  pub tags_input: String,
  /// Motion filter.
  pub motion: MotionFilter,
  /// Overlay filter.
  pub overlay: OverlayFilter,
}

impl DiscoveryCacheKey {
  /// Builds a normalized cache key from `mode` and `filter`.
  #[must_use]
  pub fn from_filter(mode: DiscoveryMode, filter: &EmoteFilter) -> Self {
    Self {
      mode,
      query: filter.query.trim().to_owned(),
      tags_input: filter.tags_input.trim().to_owned(),
      motion: filter.motion,
      overlay: filter.overlay,
    }
  }
}

/// Cached discovery state for one [`DiscoveryCacheKey`].
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct DiscoveryCacheEntry {
  /// Accumulated discovery emotes (deduplicated across appended pages).
  pub emotes: Vec<DiscoveryEmote>,
  /// Highest loaded 1-based page index.
  pub page: u32,
  /// Total page count reported by 7TV.
  pub page_count: u32,
  /// Timestamp (seconds) when stored or last appended.
  pub loaded_at_secs: u64,
}

/// Bounded TTL cache for 7TV discovery pages with monotonic ticket fencing.
#[derive(Clone, Debug)]
pub struct DiscoveryCache {
  entries: BTreeMap<DiscoveryCacheKey, DiscoveryCacheEntry>,
  active_key: Option<DiscoveryCacheKey>,
  active_emotes: Vec<DiscoveryEmote>,
  active_page: u32,
  active_page_count: u32,
  ticket: u64,
  ttl_secs: u64,
  max_entries: usize,
}

impl Default for DiscoveryCache {
  fn default() -> Self {
    Self::new(DISCOVERY_CACHE_TTL_SECS, MAX_DISCOVERY_CACHE_ENTRIES)
  }
}

impl DiscoveryCache {
  /// Creates an empty discovery cache with the given `ttl_secs` and `max_entries` cap.
  #[must_use]
  pub const fn new(ttl_secs: u64, max_entries: usize) -> Self {
    Self {
      entries: BTreeMap::new(),
      active_key: None,
      active_emotes: Vec::new(),
      active_page: 0,
      active_page_count: 0,
      ticket: 0,
      ttl_secs,
      max_entries,
    }
  }

  /// Advances and returns a new request ticket to fence stale responses.
  pub const fn begin_request(&mut self) -> u64 {
    self.ticket = self.ticket.saturating_add(1);
    self.ticket
  }

  /// Returns the current monotonic request ticket.
  #[must_use]
  pub const fn ticket(&self) -> u64 {
    self.ticket
  }

  /// Returns the active discovery emotes currently displayed.
  #[must_use]
  pub fn active_emotes(&self) -> &[DiscoveryEmote] {
    &self.active_emotes
  }

  /// Returns the active 1-based page number (`0` before any load).
  #[must_use]
  pub const fn active_page(&self) -> u32 {
    self.active_page
  }

  /// Returns whether another page is available after `active_page`.
  #[must_use]
  pub const fn has_more(&self) -> bool {
    self.active_page < self.active_page_count
  }

  /// Clears all cached discovery entries while keeping active list intact.
  pub fn clear(&mut self) {
    self.entries.clear();
  }

  /// Looks up a fresh cached entry for `key` at `now_secs` and installs it as active if found.
  pub fn try_apply_cached(
    &mut self,
    key: &DiscoveryCacheKey,
    now_secs: u64,
  ) -> Option<&[DiscoveryEmote]> {
    let entry = self.entries.get(key)?;
    if entry.page < 1 || now_secs.saturating_sub(entry.loaded_at_secs) >= self.ttl_secs {
      return None;
    }
    self.active_key = Some(key.clone());
    self.active_emotes.clone_from(&entry.emotes);
    self.active_page = entry.page;
    self.active_page_count = entry.page_count;
    Some(&self.active_emotes)
  }

  /// Applies a fetched `page` if `ticket` matches the latest request, updating cache and returning
  /// the merged list.
  pub fn apply_page(
    &mut self,
    ticket: u64,
    key: DiscoveryCacheKey,
    page_num: u32,
    page: &DiscoveryPage,
    now_secs: u64,
  ) -> Option<&[DiscoveryEmote]> {
    if ticket != self.ticket {
      return None;
    }
    let replace = page_num <= 1 || self.active_key.as_ref() != Some(&key);
    let merged = if replace {
      dedup_discovery_emotes(&[], &page.emotes)
    } else {
      dedup_discovery_emotes(&self.active_emotes, &page.emotes)
    };
    let entry = DiscoveryCacheEntry {
      emotes: merged.clone(),
      page: page_num,
      page_count: page.page_count,
      loaded_at_secs: now_secs,
    };
    self.store_entry(key.clone(), entry, now_secs);
    self.active_key = Some(key);
    self.active_emotes = merged;
    self.active_page = page_num;
    self.active_page_count = page.page_count;
    Some(&self.active_emotes)
  }

  fn store_entry(&mut self, key: DiscoveryCacheKey, entry: DiscoveryCacheEntry, now_secs: u64) {
    self
      .entries
      .retain(|_, existing| now_secs.saturating_sub(existing.loaded_at_secs) < self.ttl_secs);
    while self.entries.len() >= self.max_entries && !self.entries.contains_key(&key) {
      let oldest_key = self
        .entries
        .iter()
        .min_by_key(|(_, val)| val.loaded_at_secs)
        .map(|(k, _)| k.clone());
      let Some(evict) = oldest_key else {
        break;
      };
      self.entries.remove(&evict);
    }
    self.entries.insert(key, entry);
  }
}

fn dedup_discovery_emotes(
  existing: &[DiscoveryEmote],
  incoming: &[DiscoveryEmote],
) -> Vec<DiscoveryEmote> {
  let mut seen: BTreeSet<&str> = BTreeSet::new();
  let mut merged = Vec::with_capacity(existing.len().saturating_add(incoming.len()));
  for emote in existing.iter().chain(incoming.iter()) {
    if seen.insert(emote.id.as_str()) {
      merged.push(emote.clone());
    }
  }
  merged
}
