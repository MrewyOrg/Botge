//! Golden wire-contract and 7TV discovery tests for `botge_tui::wire`.
#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  clippy::assertions_on_result_states,
  reason = "golden fixture tests assert errors and JSON fields directly"
)]

use serde::de::DeserializeOwned;

use super::{
  BorderResponse, CatalogEdit, CatalogHistoryResponse, CatalogPage, CatalogPreview, DiscoveryMode,
  DiscoveryPage, EmoteChange, EmoteFilter, EmoteSettingsResponse, GuildsResponse, MotionFilter,
  OverlayFilter, RestoredCatalogResponse, VoiceSettingsResponse, WatchEvent, WatchTicket,
  build_discovery_request, emote_image_url, is_valid_seventv_id, normalize_border_hex,
  parse_seventv_page,
};

fn read_wire<T: DeserializeOwned>(name: &str) -> Result<T, Box<dyn std::error::Error>> {
  let path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
    .join("../../tests/fixtures/wire")
    .join(format!("{name}.json"));
  let body = std::fs::read_to_string(path)?;
  Ok(serde_json::from_str(&body)?)
}

#[test]
fn deserializes_all_non_game_wire_fixtures() -> Result<(), Box<dyn std::error::Error>> {
  let guilds: GuildsResponse = read_wire("guilds")?;
  assert_eq!(guilds.guilds.len(), 2);
  let alpha = guilds.guilds.first().ok_or("missing guild")?;
  assert!(alpha.administrator);
  assert_eq!(alpha.name, "Alpha");

  let catalog: CatalogPage = read_wire("catalog-page")?;
  assert!(catalog.can_manage_emotes);
  assert!(!catalog.can_compose_discovery);
  assert_eq!(catalog.emotes.len(), 2);
  let kekw = catalog.emotes.first().ok_or("missing emote")?;
  assert_eq!(
    kekw.seven_tv_id.as_deref(),
    Some("0123456789abcdef01234567")
  );
  assert_eq!(
    kekw.preview.as_deref(),
    Some("/7tv-cdn/emote/0123456789abcdef01234567/4x.webp")
  );

  let changes: Vec<EmoteChange> = read_wire("emote-changes")?;
  assert_eq!(changes.len(), 2);
  assert!(changes.first().is_some_and(|item| item.ok));
  assert!(changes.get(1).is_some_and(|item| !item.ok));

  let voice: VoiceSettingsResponse = read_wire("voice-settings")?;
  assert_eq!(voice.channels.len(), 2);
  assert_eq!(voice.voice.status_emoji.as_deref(), Some("🌴"));

  let emote_settings: EmoteSettingsResponse = read_wire("emote-settings")?;
  assert!(!emote_settings.allow_everyone);
  assert_eq!(emote_settings.roles.len(), 2);

  let border: BorderResponse = read_wire("border-color")?;
  assert_eq!(border.color, "FF7700");
  let cleared: BorderResponse = read_wire("border-cleared")?;
  assert_eq!(cleared.color, "");

  let history: CatalogHistoryResponse = read_wire("catalog-history")?;
  assert_eq!(history.current_revision, 4);
  assert_eq!(history.revisions.len(), 5);
  assert_eq!(
    history.revisions.first().map(|item| &item.edit),
    Some(&CatalogEdit::Restored { revision: 1 })
  );
  assert_eq!(
    history.revisions.get(4).map(|item| &item.edit),
    Some(&CatalogEdit::Baseline)
  );

  let preview: CatalogPreview = read_wire("catalog-preview")?;
  assert_eq!(preview.target_revision, 1);
  assert!(preview.order_changed);
  assert_eq!(preview.added, vec!["Wave"]);

  let restored: RestoredCatalogResponse = read_wire("catalog-restored")?;
  assert_eq!(restored.current_revision, 5);

  let ticket: WatchTicket = read_wire("watch-ticket")?;
  assert_eq!(ticket.ticket, "golden-watch-ticket");
  assert_eq!(
    read_wire::<WatchEvent>("watch-watching")?,
    WatchEvent::Watching
  );
  assert_eq!(
    read_wire::<WatchEvent>("watch-changed")?,
    WatchEvent::Changed
  );
  assert_eq!(
    read_wire::<WatchEvent>("watch-error")?,
    WatchEvent::Error {
      message: "Could not watch the catalog.".to_owned()
    }
  );
  Ok(())
}

#[test]
fn matches_shared_seventv_discovery_fixture() -> Result<(), Box<dyn std::error::Error>> {
  let root =
    std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/discovery");
  let input = std::fs::read_to_string(root.join("seventv-page.json"))?;
  let expected: DiscoveryPage = serde_json::from_str(&std::fs::read_to_string(
    root.join("seventv-page.expected.json"),
  )?)?;
  let actual = parse_seventv_page(&input).map_err(std::io::Error::other)?;
  assert_eq!(actual, expected);

  assert!(parse_seventv_page("not json").is_err());
  assert!(parse_seventv_page(r#"{"errors":[]}"#).is_err());
  assert!(parse_seventv_page(r#"{"data":{}}"#).is_err());
  assert!(
    parse_seventv_page(r#"{"data":{"emotes":{"search":{"pageCount":-1,"items":[]}}}}"#).is_err()
  );
  assert!(parse_seventv_page(r#"{"data":{"emotes":{"search":{"pageCount":1}}}}"#).is_err());
  Ok(())
}

#[test]
fn validates_ids_borders_filters_urls_and_requests() -> Result<(), &'static str> {
  assert!(is_valid_seventv_id("60ae958e229664e8667aea38"));
  assert!(is_valid_seventv_id("01JABCDEFGHJKMNPQRSTVWXYZ0"));
  assert!(!is_valid_seventv_id("short"));
  assert!(!is_valid_seventv_id("60ae958e229664e8667aea3z"));

  assert_eq!(normalize_border_hex("")?, "");
  assert_eq!(normalize_border_hex(" #ff7700 ")?, "FF7700");
  assert!(normalize_border_hex("12345").is_err());
  assert!(normalize_border_hex("GGGGGG").is_err());

  assert_eq!(
    emote_image_url("/7tv-cdn/emote/abc/2x.webp", true)
      .as_ref()
      .map(url::Url::as_str),
    Some("https://cdn.7tv.app/emote/abc/2x.gif")
  );
  assert_eq!(
    emote_image_url("/7tv-cdn/emote/abc/2x.webp?size=1", false)
      .as_ref()
      .map(url::Url::as_str),
    Some("https://cdn.7tv.app/emote/abc/2x.png?size=1")
  );
  assert!(emote_image_url("/7tv-cdn/../secret.png", false).is_none());
  assert!(emote_image_url("/7tv-cdn/a\\b.png", false).is_none());
  assert!(emote_image_url("/7tv-cdn/emote/abc/2x.avif", false).is_none());
  assert!(emote_image_url("https://evil.example/a.png", false).is_none());
  assert!(emote_image_url("/7tv-cdn/bad host/a.png", false).is_none());
  assert!(emote_image_url("/7tv-cdn/", false).is_none());
  assert_eq!(
    emote_image_url("/7tv-cdn/emote/abc/noext", false)
      .as_ref()
      .map(url::Url::as_str),
    Some("https://cdn.7tv.app/emote/abc/noext.png")
  );
  assert_eq!(
    emote_image_url("/7tv-cdn/noext", false)
      .as_ref()
      .map(url::Url::as_str),
    Some("https://cdn.7tv.app/noext.png")
  );
  assert_eq!(
    emote_image_url("/7tv-cdn/file.webp", false)
      .as_ref()
      .map(url::Url::as_str),
    Some("https://cdn.7tv.app/file.png")
  );
  assert_eq!(
    emote_image_url("/7tv-cdn/dir.v1/noext", false)
      .as_ref()
      .map(url::Url::as_str),
    Some("https://cdn.7tv.app/dir.v1/noext.png")
  );
  let many_tags: Vec<String> = (0..35).map(|i| format!("t{i}")).collect();
  let capped = super::read_discovery_tags(Some(&serde_json::json!(many_tags)));
  assert_eq!(capped.len(), 32);
  Ok(())
}

#[test]
fn evaluates_filters_and_discovery_requests() {
  let filter = EmoteFilter {
    query: "cat".to_owned(),
    tags_input: "dance, cute".to_owned(),
    motion: MotionFilter::Any.next(),
    overlay: OverlayFilter::Any.next(),
    ..EmoteFilter::default()
  };
  assert_eq!(filter.motion.label(), "Animated");
  assert_eq!(filter.overlay.label(), "Overlay");
  assert_eq!(filter.motion.next().label(), "Static");
  assert_eq!(filter.overlay.next().label(), "Base");
  assert_eq!(MotionFilter::Static.next(), MotionFilter::Any);
  assert_eq!(OverlayFilter::Regular.next(), OverlayFilter::Any);
  assert_eq!(MotionFilter::Any.label(), "Any");
  assert_eq!(OverlayFilter::Any.label(), "Any");
  let req = build_discovery_request(DiscoveryMode::Trending, 2, &filter);
  assert_eq!(
    req
      .pointer("/variables/sort/sortBy")
      .and_then(serde_json::Value::as_str),
    Some("TRENDING_WEEKLY")
  );
  assert_eq!(
    req
      .pointer("/variables/filters/animated")
      .and_then(serde_json::Value::as_bool),
    Some(true)
  );
  assert_eq!(
    req
      .pointer("/variables/tags/match")
      .and_then(serde_json::Value::as_str),
    Some("ALL")
  );

  let top_req = build_discovery_request(DiscoveryMode::Top, 1, &EmoteFilter::default());
  assert_eq!(
    top_req
      .pointer("/variables/sort/sortBy")
      .and_then(serde_json::Value::as_str),
    Some("TOP_ALL_TIME")
  );
  assert!(
    top_req
      .pointer("/variables/tags")
      .is_some_and(serde_json::Value::is_null)
  );
  let static_req = build_discovery_request(
    DiscoveryMode::Top,
    1,
    &EmoteFilter {
      motion: MotionFilter::Static,
      overlay: OverlayFilter::Regular,
      ..EmoteFilter::default()
    },
  );
  assert_eq!(
    static_req
      .pointer("/variables/filters/animated")
      .and_then(serde_json::Value::as_bool),
    Some(false)
  );
  assert_eq!(
    static_req
      .pointer("/variables/filters/defaultZeroWidth")
      .and_then(serde_json::Value::as_bool),
    Some(false)
  );
}

#[test]
fn matches_emote_filters() {
  let mut filter = EmoteFilter {
    query: "cat".to_owned(),
    tags_input: "dance, cute".to_owned(),
    motion: MotionFilter::Animated,
    overlay: OverlayFilter::Overlaying,
    ..EmoteFilter::default()
  };
  let emote = super::CatalogEmote::from(super::DiscoveryEmote {
    id: "01JABCDEFGHJKMNPQRSTVWXYZ0".to_owned(),
    name: "catJAM".to_owned(),
    image: "/7tv-cdn/emote/01JABCDEFGHJKMNPQRSTVWXYZ0/2x.webp".to_owned(),
    preview: None,
    animated: true,
    overlay: true,
    tags: vec!["Dance".to_owned(), "Cute".to_owned()],
  });
  assert!(filter.matches(&emote));
  filter.motion = MotionFilter::Static;
  assert!(!filter.matches(&emote));
  filter.motion = MotionFilter::Animated;
  filter.overlay = OverlayFilter::Regular;
  assert!(!filter.matches(&emote));
  filter.overlay = OverlayFilter::Any;
  filter.query = "dog".to_owned();
  assert!(!filter.matches(&emote));
  let any_filter = EmoteFilter::default();
  assert!(any_filter.matches(&emote));
  let static_match = EmoteFilter {
    motion: MotionFilter::Static,
    overlay: OverlayFilter::Regular,
    ..EmoteFilter::default()
  };
  let static_base = super::CatalogEmote {
    animated: false,
    overlaying: false,
    ..emote
  };
  assert!(static_match.matches(&static_base));
  assert!(!static_match.matches(&super::CatalogEmote {
    overlaying: true,
    ..static_base.clone()
  }));
  assert!(
    !(EmoteFilter {
      overlay: OverlayFilter::Overlaying,
      ..EmoteFilter::default()
    })
    .matches(&static_base)
  );
}
