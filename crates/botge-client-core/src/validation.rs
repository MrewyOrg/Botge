//! Canonical validation and URL normalization shared across Botge companion clients.

use std::fmt;

use serde::{Deserialize, Serialize};
use url::Url;

/// Characters used for generated Guess room codes (omitting ambiguous `0`, `1`, `I`, `L`, `O`).
pub const ROOM_CODE_ALPHABET: &[u8] = b"23456789ABCDEFGHJKMNPQRSTUVWXYZ";
/// Number of characters in a randomly generated Guess room code.
pub const ROOM_CODE_LENGTH: usize = 6;
/// Maximum accepted length of a typed Guess room code (excluding `app-`).
pub const ROOM_CODE_MAX_LENGTH: usize = 32;
/// Minimum length of a Discord numeric snowflake identifier.
const MIN_SNOWFLAKE_LEN: usize = 17;
/// Maximum length of a Discord numeric snowflake identifier.
const MAX_SNOWFLAKE_LEN: usize = 20;
/// Maximum byte length accepted for a bearer token.
const MAX_BEARER_TOKEN_LEN: usize = 2048;

/// Validation error returned by pure validation and normalization helpers.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct ValidationError {
  /// User-facing validation error message.
  pub message: String,
}

impl ValidationError {
  /// Creates a [`ValidationError`] with `message`.
  #[must_use]
  pub fn new(message: impl Into<String>) -> Self {
    Self {
      message: message.into(),
    }
  }

  /// Returns the user-facing error message.
  #[must_use]
  pub fn message(&self) -> &str {
    &self.message
  }
}

impl fmt::Display for ValidationError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(&self.message)
  }
}

impl std::error::Error for ValidationError {}

/// Policy controlling how Botge server base URLs are normalized and restricted.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ServerUrlPolicy {
  /// Requires an explicit scheme (`https://` or `http://` on `127.0.0.1`, `localhost`, `::1`, `[::1]`).
  Strict,
  /// Auto-prepends `https://` for scheme-less dotted hosts, strips `/app/v1`, and restricts
  /// loopback `http://` strictly to `127.0.0.1` and `localhost`.
  ExtensionUserInput,
}

/// Normalized Botge server base URL and matching origin permission pattern.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct NormalizedUrl {
  /// Normalized base URL without a trailing slash.
  pub base_url: String,
  /// Host permission pattern (`<scheme>://<host>/*`).
  pub origin_pattern: String,
}

/// Policy controlling how `/7tv-cdn/...` paths are resolved to `https://cdn.7tv.app/...` URLs.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CdnUrlPolicy {
  /// Keeps the path and extension as provided (used by browser/extension clients).
  PreserveExtension,
  /// Rejects `.avif` and rewrites the file stem to `.gif` (animated) or `.png` (static).
  ForceGifOrPng,
}

/// Validated Guess room code (`app-<code>` on the server).
#[derive(Clone, Debug, Deserialize, Eq, Hash, PartialEq, Serialize)]
pub struct GameRoomCode {
  code: String,
}

impl GameRoomCode {
  /// Parses a typed or shared Guess room code, stripping an optional `app-` prefix.
  #[must_use]
  pub fn parse(raw: &str) -> Option<Self> {
    let upper = raw.trim().to_ascii_uppercase();
    let trimmed = upper.strip_prefix("APP-").unwrap_or(&upper);
    let valid_len = (1..=ROOM_CODE_MAX_LENGTH).contains(&trimmed.len());
    let valid_chars = trimmed.bytes().all(|byte| byte.is_ascii_alphanumeric());
    (valid_len && valid_chars).then(|| Self {
      code: trimmed.to_owned(),
    })
  }

  /// Derives a deterministic 6-character room code from 6 random bytes.
  #[must_use]
  pub fn from_random_bytes(bytes: [u8; ROOM_CODE_LENGTH]) -> Self {
    let mut code = String::with_capacity(ROOM_CODE_LENGTH);
    for byte in bytes {
      let idx = usize::from(byte) % ROOM_CODE_ALPHABET.len();
      let ch = ROOM_CODE_ALPHABET.get(idx).copied().unwrap_or(b'2');
      code.push(char::from(ch));
    }
    Self { code }
  }

  /// Returns the normalized uppercase room code without `app-`.
  #[must_use]
  pub fn code(&self) -> &str {
    &self.code
  }

  /// Returns the server-side instance ID (`app-<code>`).
  #[must_use]
  pub fn instance_id(&self) -> String {
    format!("app-{}", self.code)
  }
}

impl fmt::Display for GameRoomCode {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(&self.code)
  }
}

/// Validates a 7TV emote or set ID (24 ASCII hex chars or 26 ASCII alphanumeric chars).
#[must_use]
pub fn is_valid_seventv_id(id: &str) -> bool {
  match id.len() {
    24 => id.bytes().all(|byte| byte.is_ascii_hexdigit()),
    26 => id.bytes().all(|byte| byte.is_ascii_alphanumeric()),
    _ => false,
  }
}

/// Extracts a validated 7TV emote ID from a `https://7tv.app/emotes/<id>` URL.
#[must_use]
pub fn parse_seventv_emote_url(raw: &str) -> Option<String> {
  let url = Url::parse(raw.trim()).ok()?;
  if url.scheme() != "https" || url.host_str() != Some("7tv.app") {
    return None;
  }
  let rest = url.path().strip_prefix("/emotes/")?;
  let id = rest.split('/').next()?;
  is_valid_seventv_id(id).then(|| id.to_owned())
}

/// Validates a Discord numeric snowflake string (`17..=20` ASCII digits after trimming).
///
/// # Errors
///
/// Returns [`ValidationError`] if the trimmed string is empty, outside `17..=20` bytes, or
/// contains non-digit characters.
pub fn validate_snowflake(raw: &str, label: &str) -> Result<String, ValidationError> {
  let trimmed = raw.trim();
  if trimmed.is_empty() {
    return Err(ValidationError::new(format!("{label} is required.")));
  }
  let valid_len = (MIN_SNOWFLAKE_LEN..=MAX_SNOWFLAKE_LEN).contains(&trimmed.len());
  let all_digits = trimmed.bytes().all(|byte| byte.is_ascii_digit());
  if !valid_len || !all_digits {
    return Err(ValidationError::new(format!(
      "Invalid {label}: expected {MIN_SNOWFLAKE_LEN}-{MAX_SNOWFLAKE_LEN} ASCII digits."
    )));
  }
  Ok(trimmed.to_owned())
}

/// Parses a Discord ID in canonical non-zero decimal form.
#[must_use]
pub fn discord_id(raw: &str) -> Option<u64> {
  let id: u64 = raw.parse().ok()?;
  (id != 0 && id.to_string() == raw).then_some(id)
}

/// Validates a bearer token (`1..=2048` ASCII characters in `[A-Za-z0-9_.\-~+/=]`).
#[must_use]
pub fn is_valid_bearer_token(raw: &str) -> bool {
  (1..=MAX_BEARER_TOKEN_LEN).contains(&raw.len())
    && raw.bytes().all(|byte| {
      byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'.' | b'-' | b'~' | b'+' | b'/' | b'=')
    })
}

/// Checks whether `input` starts with an RFC 3986 scheme prefix (`<scheme>:`).
fn has_url_scheme_prefix(input: &str) -> bool {
  let Some((prefix, _)) = input.split_once(':') else {
    return false;
  };
  let mut chars = prefix.chars();
  let Some(first) = chars.next() else {
    return false;
  };
  first.is_ascii_alphabetic()
    && chars.all(|ch| ch.is_ascii_alphanumeric() || matches!(ch, '+' | '-' | '.'))
}

/// Validates and normalizes a Botge server base URL according to `policy`.
///
/// # Errors
///
/// Returns [`ValidationError`] if the URL is empty, malformed, uses a disallowed scheme or
/// loopback host for `policy`, embeds credentials, or carries query/fragment components.
pub fn normalize_api_base_url(
  raw: &str,
  policy: ServerUrlPolicy,
) -> Result<NormalizedUrl, ValidationError> {
  let trimmed = raw.trim();
  if trimmed.is_empty() {
    return Err(ValidationError::new("Botge API base URL is required."));
  }

  let candidate = match policy {
    ServerUrlPolicy::Strict => trimmed.to_owned(),
    ServerUrlPolicy::ExtensionUserInput => {
      if !has_url_scheme_prefix(trimmed)
        && trimmed.contains('.')
        && !trimmed.chars().any(char::is_whitespace)
      {
        format!("https://{trimmed}")
      } else {
        trimmed.to_owned()
      }
    }
  };

  let url =
    Url::parse(&candidate).map_err(|_err| ValidationError::new("Invalid Botge API base URL."))?;
  if !url.username().is_empty() || url.password().is_some() {
    return Err(ValidationError::new(
      "Botge API base URL must not contain credentials.",
    ));
  }
  if url.query().is_some() || url.fragment().is_some() {
    return Err(ValidationError::new(
      "Botge API base URL must not include a query string or fragment.",
    ));
  }
  let host = url
    .host_str()
    .ok_or_else(|| ValidationError::new("Botge API base URL is missing a host."))?;

  let loopback_allowed = match policy {
    ServerUrlPolicy::Strict => matches!(host, "127.0.0.1" | "localhost" | "[::1]" | "::1"),
    ServerUrlPolicy::ExtensionUserInput => matches!(host, "127.0.0.1" | "localhost"),
  };
  match url.scheme() {
    "https" => {}
    "http" if loopback_allowed => {}
    other => {
      return Err(ValidationError::new(format!(
        "Botge API base URL must use https:// (or loopback http://); got `{other}://`."
      )));
    }
  }

  let origin_pattern = format!("{}://{host}/*", url.scheme());
  let base_url = match policy {
    ServerUrlPolicy::Strict => {
      let mut normalized = url.to_string();
      while normalized.ends_with('/') {
        normalized.pop();
      }
      normalized
    }
    ServerUrlPolicy::ExtensionUserInput => {
      let mut path = url.path().trim_end_matches('/').to_owned();
      if let Some(stripped) = path.strip_suffix("/app/v1") {
        path = stripped.trim_end_matches('/').to_owned();
      }
      let origin = url.origin().ascii_serialization();
      if path.is_empty() {
        origin
      } else {
        format!("{origin}{path}")
      }
    }
  };

  Ok(NormalizedUrl {
    base_url,
    origin_pattern,
  })
}

/// Normalizes a border hex color input to uppercase `RRGGBB` or empty string.
///
/// # Errors
///
/// Returns [`ValidationError`] unless trimming and removing an optional leading `#` yields
/// either an empty string or exactly six ASCII hexadecimal digits.
pub fn normalize_border_hex(raw: &str) -> Result<String, ValidationError> {
  let trimmed = raw.trim();
  let hex = trimmed.strip_prefix('#').unwrap_or(trimmed);
  if hex.is_empty() {
    return Ok(String::new());
  }
  if hex.len() == 6 && hex.bytes().all(|byte| byte.is_ascii_hexdigit()) {
    return Ok(hex.to_ascii_uppercase());
  }
  Err(ValidationError::new(
    "Enter a six-digit hex color or leave it blank.",
  ))
}

/// Converts a server border hex value (or optional `#RRGGBB`) into lowercase CSS `#rrggbb`.
#[must_use]
pub fn border_css_hex(server_hex: &str) -> Option<String> {
  let normalized = normalize_border_hex(server_hex).ok()?;
  (!normalized.is_empty()).then(|| format!("#{}", normalized.to_ascii_lowercase()))
}

/// Checks whether `token` is eligible as a `/emote-compose` token (length > 1, no whitespace).
#[must_use]
pub fn is_compose_token(token: &str) -> bool {
  token.len() > 1 && !token.chars().any(char::is_whitespace)
}

/// Validates an opaque round-image token (`1..` ASCII `[A-Za-z0-9_-]`).
#[must_use]
pub fn is_valid_game_image_token(token: &str) -> bool {
  !token.is_empty()
    && token
      .bytes()
      .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'-'))
}

/// Resolves a relative `/7tv-cdn/...` path into an allowlisted `https://cdn.7tv.app/...` URL.
#[must_use]
pub fn resolve_cdn_image_url(path: &str, policy: CdnUrlPolicy, animated: bool) -> Option<String> {
  if !path.starts_with("/7tv-cdn/")
    || path.contains('\\')
    || path.contains("..")
    || path.contains('#')
  {
    return None;
  }
  let (file, query) = path.find('?').map_or((path, ""), |idx| path.split_at(idx));
  let rest = file.strip_prefix("/7tv-cdn/")?;
  if rest.is_empty()
    || file.chars().any(char::is_whitespace)
    || query.chars().any(char::is_whitespace)
  {
    return None;
  }
  let lower_file = file.to_ascii_lowercase();
  if lower_file.contains("%2e%2e") || lower_file.contains("%2e.") || lower_file.contains(".%2e") {
    return None;
  }

  let candidate = match policy {
    CdnUrlPolicy::PreserveExtension => format!("https://cdn.7tv.app/{rest}{query}"),
    CdnUrlPolicy::ForceGifOrPng => {
      if std::path::Path::new(&rest.to_ascii_lowercase())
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
      format!("https://cdn.7tv.app/{stem}.{ext}{query}")
    }
  };

  let url = Url::parse(&candidate).ok()?;
  (url.scheme() == "https"
    && url.host_str() == Some("cdn.7tv.app")
    && url.port().is_none()
    && url.username().is_empty()
    && url.password().is_none()
    && url.fragment().is_none())
  .then(|| url.to_string())
}
