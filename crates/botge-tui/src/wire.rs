//! Wire types and validation re-exported from `botge-client-core` for `botge-tui`.

use botge_client_core::{
  discovery::CdnOrigin,
  validation::{CdnUrlPolicy, resolve_cdn_image_url},
};
use url::Url;

#[cfg(test)]
#[doc(inline)]
pub(crate) use botge_client_core::discovery::read_discovery_tags;
#[doc(inline)]
pub use botge_client_core::discovery::{
  DiscoveryEmote, DiscoveryMode, DiscoveryPage, EmoteFilter, MotionFilter, OverlayFilter,
  build_discovery_request,
};
#[doc(inline)]
pub use botge_client_core::validation::is_valid_seventv_id;
#[doc(inline)]
pub use botge_client_core::wire::{
  AddEmoteResponse, ApiErrorBody, BorderResponse, CatalogEdit, CatalogEmote,
  CatalogHistoryResponse, CatalogPage, CatalogPreview, CatalogRevision, ChangeEmoteRequest,
  ChangeEmotesRequest, ConfirmRestoreRequest, DISCOVERY_PAGE_SIZE, EmoteAction, EmoteChange,
  EmoteSettingsResponse, GuildEmotesPayload, GuildRequest, GuildRole, GuildsResponse,
  MAX_BATCH_EMOTES, PreviewRevisionRequest, RemoveEmoteResponse, RestoredCatalogResponse,
  SaveBorderRequest, SaveEmoteSettingsRequest, SaveVoiceSettingsRequest, SharedGuild, VoiceChannel,
  VoiceSettings, VoiceSettingsResponse, WatchCommand, WatchEvent, WatchTicket,
};

/// Normalizes a border hex color input to uppercase `RRGGBB` or empty string.
///
/// # Errors
///
/// Returns an error unless trimming and removing an optional leading `#` yields either an empty
/// string or exactly six ASCII hexadecimal digits.
pub fn normalize_border_hex(raw: &str) -> Result<String, &'static str> {
  botge_client_core::validation::normalize_border_hex(raw)
    .map_err(|_err| "Enter a six-digit hex color or leave it blank.")
}

/// Converts a catalog image path (`/7tv-cdn/...`) into a downloadable CDN URL.
///
/// Animated 7TV emotes request `.gif` and static emotes request `.png` so pure-Rust decoding stays
/// uniform and reliable.
#[must_use]
pub fn emote_image_url(path: &str, animated: bool) -> Option<Url> {
  let resolved = resolve_cdn_image_url(path, CdnUrlPolicy::ForceGifOrPng, animated)?;
  Url::parse(&resolved).ok()
}

/// Parses a 7TV v4 GraphQL discovery response and drops unsafe or malformed entries.
///
/// # Errors
///
/// Returns an error when the JSON document is malformed, reports GraphQL errors, or omits the
/// `pageCount`/`items` fields.
pub fn parse_seventv_page(raw: &str) -> Result<DiscoveryPage, &'static str> {
  botge_client_core::discovery::parse_seventv_page(raw, CdnOrigin::RelativeProxy)
}

#[cfg(test)]
mod tests;
