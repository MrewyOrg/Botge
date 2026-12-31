//! Pure in-memory unit and property tests (Miri-safe, no filesystem/clock calls).

use std::collections::BTreeSet;

use proptest::prelude::*;

use crate::{
  catalog_sync::{
    CatalogSyncState, WatchEffect, WatchEventInput, WatchReducer, WatchStatus, socket_ws_url,
    watch_delay_ms, watch_delay_secs, watch_ws_url,
  },
  discovery::{
    CatalogParseMode, CdnOrigin, DiscoveryCache, DiscoveryCacheKey, DiscoveryEmote, DiscoveryMode,
    DiscoveryPage, EmoteFilter, MotionFilter, OverlayFilter, build_discovery_request,
    parse_catalog_snapshot, parse_server_catalog, parse_seventv_page, read_discovery_tags,
    resolve_discovery_against_catalog, synthetic_tags,
  },
  guess::{GuessEffect, GuessState, format_hint_slots, limited_guess, reconnect_delay_ms},
  oauth::{
    ActivityAccessToken, AuthSessionReducer, DISCORD_AUTHORIZE_ENDPOINT, DISCORD_REVOKE_ENDPOINT,
    DISCORD_TOKEN_ENDPOINT, EnsureTokenOutcome, OAuthCallbackError, OAuthTokens, RefreshCompletion,
    TokenError, base64url_no_pad, build_authorize_url, build_refresh_form, build_revoke_form,
    build_token_exchange_form, constant_time_eq, parse_activity_access_token,
    parse_discord_token_response, validate_oauth_callback, validate_oauth_callback_with_redirect,
  },
  validation::{
    CdnUrlPolicy, GameRoomCode, ServerUrlPolicy, ValidationError, border_css_hex, discord_id,
    is_compose_token, is_valid_bearer_token, is_valid_game_image_token, is_valid_seventv_id,
    normalize_api_base_url, normalize_border_hex, parse_seventv_emote_url, resolve_cdn_image_url,
    validate_snowflake,
  },
  wire::{
    ApiError, ApiErrorKind, CatalogEmote, CatalogPage, EmoteChange, GameCommand, GameMessage,
    GamePhase, GameScore, GameSnapshot, MAX_BATCH_EMOTES, MAX_GUESS_BYTES, WatchEvent,
    map_http_error,
  },
};

type TestResult = Result<(), Box<dyn std::error::Error>>;

#[test]
fn wire_errors_and_snapshot_deserialization_handle_edges() -> TestResult {
  let err = map_http_error(401, br#"{"message":"expired","code":"oauth_expired"}"#);
  assert!(err.is_oauth_expired());
  assert_eq!(err.kind(), ApiErrorKind::OAuthExpired);
  assert_eq!(err.message(), "expired");
  assert_eq!(err.to_string(), "expired");

  for (status, expected) in [
    (400, ApiErrorKind::InvalidInput),
    (403, ApiErrorKind::Forbidden),
    (404, ApiErrorKind::NotFound),
    (409, ApiErrorKind::Conflict),
    (429, ApiErrorKind::RateLimited),
    (502, ApiErrorKind::Unavailable),
    (418, ApiErrorKind::Malformed),
  ] {
    assert_eq!(map_http_error(status, b"").kind(), expected);
  }
  assert_eq!(
    map_http_error(401, br#"{"message":"  "}"#).kind(),
    ApiErrorKind::OAuthExpired
  );
  assert_eq!(
    ApiError::new(ApiErrorKind::Network, "offline").message(),
    "offline"
  );

  let clamped: GameSnapshot = serde_json::from_str(
    r#"{"phase":"round","round":1,"rounds":3,"roundMs":20000,"remainingMs":-250,"players":[]}"#,
  )?;
  assert_eq!(clamped.remaining_ms, Some(0));
  assert_eq!(clamped.guesses, []);

  assert!(
    serde_json::from_str::<GameSnapshot>(
      r#"{"phase":"round","round":-1,"rounds":3,"roundMs":20000,"players":[]}"#
    )
    .is_err()
  );

  let legacy: CatalogEmote = serde_json::from_str(
    r#"{"name":"KEKW","source":"7TV","image":"/7tv-cdn/emote/1/2x.webp","animated":false,"zeroWidth":true}"#,
  )?;
  assert!(legacy.overlaying);
  Ok(())
}

#[test]
fn validation_covers_ids_snowflakes_urls_and_tokens() -> TestResult {
  assert_eq!(
    ValidationError::new("bad").to_string(),
    ValidationError::new("bad").message()
  );
  assert!(is_valid_seventv_id("60ae958e229664e8667aea38"));
  assert!(is_valid_seventv_id("01JABCDEFGHJKMNPQRSTVWXYZ0"));
  assert!(!is_valid_seventv_id("short"));
  assert!(!is_valid_seventv_id("60ae958e229664e8667aea3z"));
  assert_eq!(
    parse_seventv_emote_url("https://7tv.app/emotes/01JABCDEFGHJKMNPQRSTVWXYZ0/sub"),
    Some("01JABCDEFGHJKMNPQRSTVWXYZ0".to_owned())
  );
  assert_eq!(
    parse_seventv_emote_url("http://7tv.app/emotes/60ae958e229664e8667aea38"),
    None
  );
  assert_eq!(parse_seventv_emote_url("not-a-url"), None);

  assert_eq!(
    validate_snowflake(" 12345678901234567 ", "id")?,
    "12345678901234567"
  );
  assert!(validate_snowflake("", "id").is_err());
  assert!(validate_snowflake("123", "id").is_err());
  assert_eq!(discord_id("42"), Some(42));
  assert_eq!(discord_id("0"), None);
  assert_eq!(discord_id("042"), None);

  assert!(is_valid_bearer_token("tok_A1.-~+/="));
  assert!(!is_valid_bearer_token(""));
  assert!(!is_valid_bearer_token("bad token"));

  assert_eq!(
    normalize_api_base_url("https://botge.example.com///", ServerUrlPolicy::Strict)?.base_url,
    "https://botge.example.com"
  );
  assert_eq!(
    normalize_api_base_url("http://[::1]:3080/", ServerUrlPolicy::Strict)?.origin_pattern,
    "http://[::1]/*"
  );
  assert!(
    normalize_api_base_url("http://[::1]:3080/", ServerUrlPolicy::ExtensionUserInput).is_err()
  );
  assert_eq!(
    normalize_api_base_url(
      "botge.example.com/app/v1/",
      ServerUrlPolicy::ExtensionUserInput
    )?
    .base_url,
    "https://botge.example.com"
  );
  assert_eq!(
    normalize_api_base_url(
      "https://botge.example.com/sub/app/v1",
      ServerUrlPolicy::ExtensionUserInput
    )?
    .base_url,
    "https://botge.example.com/sub"
  );
  for bad in [
    "   ",
    ":invalid",
    "https://u:p@botge.example.com",
    "https://botge.example.com?a=1",
    "mailto:user@example.com",
    "http://example.com",
  ] {
    assert!(normalize_api_base_url(bad, ServerUrlPolicy::Strict).is_err());
  }
  assert!(normalize_api_base_url(":invalid", ServerUrlPolicy::ExtensionUserInput).is_err());
  Ok(())
}

#[test]
fn validation_covers_borders_cdn_and_room_codes() -> TestResult {
  assert_eq!(normalize_border_hex("")?, "");
  assert_eq!(normalize_border_hex("#abcdef")?, "ABCDEF");
  assert!(normalize_border_hex("xyz").is_err());
  assert_eq!(border_css_hex("FF7700").as_deref(), Some("#ff7700"));
  assert_eq!(border_css_hex("").as_deref(), None);

  assert!(is_compose_token("KEKW"));
  assert!(!is_compose_token("a"));
  assert!(!is_compose_token("a b"));

  assert!(is_valid_game_image_token("tok_1-a"));
  assert!(!is_valid_game_image_token(""));
  assert!(!is_valid_game_image_token("bad/tok"));

  assert_eq!(
    resolve_cdn_image_url(
      "/7tv-cdn/emote/abc/2x.webp",
      CdnUrlPolicy::PreserveExtension,
      true
    )
    .as_deref(),
    Some("https://cdn.7tv.app/emote/abc/2x.webp")
  );
  assert_eq!(
    resolve_cdn_image_url(
      "/7tv-cdn/emote/abc/2x.webp?x=1",
      CdnUrlPolicy::ForceGifOrPng,
      true
    )
    .as_deref(),
    Some("https://cdn.7tv.app/emote/abc/2x.gif?x=1")
  );
  assert_eq!(
    resolve_cdn_image_url("/7tv-cdn/noext", CdnUrlPolicy::ForceGifOrPng, false).as_deref(),
    Some("https://cdn.7tv.app/noext.png")
  );
  assert_eq!(
    resolve_cdn_image_url("/7tv-cdn/dir.v1/noext", CdnUrlPolicy::ForceGifOrPng, false).as_deref(),
    Some("https://cdn.7tv.app/dir.v1/noext.png")
  );
  assert_eq!(
    resolve_cdn_image_url(
      "/7tv-cdn/emote/abc/2x.avif",
      CdnUrlPolicy::ForceGifOrPng,
      false
    ),
    None
  );
  for bad in [
    "/7tv-cdn/%2e%2e/x.png",
    "/7tv-cdn/a.png#frag",
    "/7tv-cdn/a b.png",
    "/7tv-cdn/",
    "https://evil.example/a.png",
  ] {
    assert_eq!(
      resolve_cdn_image_url(bad, CdnUrlPolicy::PreserveExtension, false),
      None
    );
  }

  let parsed = GameRoomCode::parse(" app-k7qf2m ").ok_or("expected valid room code")?;
  assert_eq!(parsed.code(), "K7QF2M");
  assert_eq!(parsed.instance_id(), "app-K7QF2M");
  assert_eq!(parsed.to_string(), "K7QF2M");
  assert_eq!(GameRoomCode::parse("app-"), None);
  let generated = GameRoomCode::from_random_bytes([0, 1, 2, 3, 4, 5]);
  assert_eq!(generated.code(), "234567");
  Ok(())
}

#[test]
fn oauth_covers_tokens_and_callbacks() -> TestResult {
  let tokens = OAuthTokens {
    access_token: "secret-a".to_owned(),
    refresh_token: Some("secret-r".to_owned()),
    expires_at: 1000,
    scope: "identify".to_owned(),
  };
  let dbg = format!("{tokens:?}");
  assert!(!dbg.contains("secret-a"));
  assert!(!dbg.contains("secret-r"));
  assert!(!tokens.is_expiring(969, 30));
  assert!(tokens.is_expiring(970, 30));

  let act = ActivityAccessToken {
    value: "act-secret".to_owned(),
    expires_at_ms: 5000,
  };
  assert!(!format!("{act:?}").contains("act-secret"));
  assert!(act.is_valid(4999));
  assert!(!act.is_valid(5000));

  assert_eq!(base64url_no_pad(b"f"), "Zg");
  assert_eq!(base64url_no_pad(b"fo"), "Zm8");
  assert_eq!(base64url_no_pad(b"foo"), "Zm9v");
  assert!(constant_time_eq("abc", "abc"));
  assert!(!constant_time_eq("abc", "abd"));
  assert!(!constant_time_eq("abc", "ab"));

  assert_eq!(TokenError::Rejected("bad".to_owned()).to_string(), "bad");
  assert_eq!(
    OAuthCallbackError::StateMismatch.to_string(),
    "OAuth callback state mismatch."
  );
  assert_eq!(
    OAuthCallbackError::InvalidUrl("bad".to_owned()).to_string(),
    "bad"
  );
  assert_eq!(
    OAuthCallbackError::Denied("denied".to_owned()).to_string(),
    "Discord authorization denied: denied"
  );
  assert_eq!(
    OAuthCallbackError::MissingCode.to_string(),
    "OAuth callback omitted a valid authorization code."
  );

  assert!(parse_discord_token_response(429, "{}", 0).is_err());
  assert!(parse_discord_token_response(400, r#"{"error":"invalid_grant"}"#, 0).is_err());
  assert!(parse_discord_token_response(401, "nope", 0).is_err());
  assert!(parse_discord_token_response(500, "{}", 0).is_err());
  assert!(parse_discord_token_response(200, "not-json", 0).is_err());
  assert!(parse_discord_token_response(200, r#"{"access_token":""}"#, 0).is_err());
  assert!(parse_discord_token_response(200, r#"{"access_token":"a","expires_in":0}"#, 0).is_err());

  assert!(parse_activity_access_token(500, "", 0).is_err());
  assert!(parse_activity_access_token(401, r#"{"message":"no"}"#, 0).is_err());
  assert!(parse_activity_access_token(200, "bad", 0).is_err());
  assert!(parse_activity_access_token(200, r#"{"accessToken":"a","expiresIn":-1}"#, 0).is_err());
  let huge = parse_activity_access_token(200, r#"{"accessToken":"a","expiresIn":1e20}"#, 10)?;
  assert!(huge.expires_at_ms > 10);

  let auth_url = build_authorize_url(
    DISCORD_AUTHORIZE_ENDPOINT,
    "123456789012345678",
    "http://127.0.0.1:4317/callback",
    "chal",
    "st",
  )?;
  assert!(auth_url.contains("code_challenge_method=S256"));
  assert!(build_authorize_url("not a url", "c", "r", "ch", "st").is_err());
  assert_eq!(build_token_exchange_form("c", "cd", "r", "v").len(), 5);
  assert_eq!(build_refresh_form("c", "rf").len(), 3);
  assert_eq!(build_revoke_form("c", "tk").len(), 3);
  assert_ne!(DISCORD_TOKEN_ENDPOINT, "");
  assert_ne!(DISCORD_REVOKE_ENDPOINT, "");

  assert_eq!(
    validate_oauth_callback("http://127.0.0.1:4317/callback?state=s&code=c1", "s")?,
    "c1"
  );
  assert!(
    validate_oauth_callback(
      "http://127.0.0.1/cb?state=s&error=access_denied&error_description=no",
      "s"
    )
    .is_err()
  );
  assert!(validate_oauth_callback("http://127.0.0.1/cb?code=c1", "s").is_err());
  assert!(validate_oauth_callback("http://127.0.0.1/cb?state=s&code=", "s").is_err());
  assert!(
    validate_oauth_callback_with_redirect(
      "http://127.0.0.1:4317/callback?state=s&code=c1",
      "http://127.0.0.1:4317/callback",
      "s"
    )
    .is_ok()
  );
  assert!(
    validate_oauth_callback_with_redirect(
      "http://localhost:4317/callback?state=s&code=c1",
      "http://127.0.0.1:4317/callback",
      "s"
    )
    .is_err()
  );
  assert!(validate_oauth_callback_with_redirect("bad", "http://127.0.0.1/cb", "s").is_err());
  assert!(validate_oauth_callback_with_redirect("http://127.0.0.1/cb", "bad", "s").is_err());
  Ok(())
}

#[test]
fn oauth_reducer_handles_refresh_failures_and_signout() {
  let mut reducer = AuthSessionReducer::default();
  assert!(!reducer.is_signed_in());
  assert_eq!(reducer.epoch(), 0);
  assert_eq!(
    reducer.ensure_valid_token(0),
    EnsureTokenOutcome::NeedsSignIn
  );
  assert_eq!(reducer.force_refresh(), EnsureTokenOutcome::NeedsSignIn);
  assert!(!reducer.should_retry_oauth_expired());

  reducer.sign_in(OAuthTokens {
    access_token: "a1".to_owned(),
    refresh_token: None,
    expires_at: 100,
    scope: "identify".to_owned(),
  });
  assert_eq!(
    reducer.ensure_valid_token(80),
    EnsureTokenOutcome::NeedsSignIn
  );
  reducer.sign_in(OAuthTokens {
    access_token: "a1".to_owned(),
    refresh_token: None,
    expires_at: 100,
    scope: "identify".to_owned(),
  });
  assert_eq!(reducer.force_refresh(), EnsureTokenOutcome::NeedsSignIn);

  reducer.sign_in(OAuthTokens {
    access_token: "secret-a".to_owned(),
    refresh_token: Some("secret-r".to_owned()),
    expires_at: 1000,
    scope: "identify".to_owned(),
  });
  assert!(matches!(
    reducer.ensure_valid_token(975),
    EnsureTokenOutcome::StartRefresh { epoch: 5, .. }
  ));
  assert!(matches!(
    reducer.force_refresh(),
    EnsureTokenOutcome::AwaitInFlightRefresh {
      epoch: 5,
      waiters: 1
    }
  ));
  assert!(!reducer.fail_refresh(999, true));
  assert!(!reducer.fail_refresh(5, false));
  assert!(reducer.is_signed_in());
  assert!(matches!(
    reducer.force_refresh(),
    EnsureTokenOutcome::StartRefresh { epoch: 5, .. }
  ));
  assert!(reducer.fail_refresh(5, true));
  assert!(!reducer.is_signed_in());
  assert!(!reducer.fail_refresh(6, true));
  assert_eq!(
    reducer.complete_refresh(
      6,
      OAuthTokens {
        access_token: "x".to_owned(),
        refresh_token: None,
        expires_at: 200,
        scope: "identify".to_owned(),
      }
    ),
    RefreshCompletion::DiscardedSignedOut
  );
}

#[test]
fn discovery_filtering_and_parsing_work() -> TestResult {
  assert_eq!(MotionFilter::Any.next().label(), "Animated");
  assert_eq!(MotionFilter::Animated.next().label(), "Static");
  assert_eq!(MotionFilter::Static.next().label(), "Any");
  assert_eq!(OverlayFilter::Any.next().label(), "Overlay");
  assert_eq!(OverlayFilter::Overlaying.next().label(), "Base");
  assert_eq!(OverlayFilter::Regular.next().label(), "Any");

  let mut filter = EmoteFilter::with_synthetic_tags();
  filter.query = "kek".to_owned();
  filter.tags_input = "7tv, animated, regular, added, laugh".to_owned();
  filter.motion = MotionFilter::Animated;
  filter.overlay = OverlayFilter::Regular;
  filter.added_only = true;
  let emote = CatalogEmote {
    name: "KEKW".to_owned(),
    source: "7TV".to_owned(),
    image: "/7tv-cdn/emote/0123456789abcdef01234567/2x.webp".to_owned(),
    preview: None,
    animated: true,
    overlaying: false,
    tags: vec!["laugh".to_owned()],
    added: true,
    seven_tv_id: Some("0123456789abcdef01234567".to_owned()),
    compose_token: Some("KEKW".to_owned()),
  };
  assert!(filter.matches(&emote));
  assert_eq!(
    synthetic_tags(&emote),
    vec!["7TV", "Animated", "Regular", "Added"]
  );
  assert!(
    !EmoteFilter {
      added_only: true,
      ..EmoteFilter::default()
    }
    .matches(&CatalogEmote {
      added: false,
      ..emote.clone()
    })
  );
  assert!(
    !EmoteFilter {
      tags_input: "Animated".to_owned(),
      include_synthetic_tags: false,
      ..EmoteFilter::default()
    }
    .matches(&emote)
  );

  let req = build_discovery_request(DiscoveryMode::Top, 1, &filter);
  assert_eq!(
    req
      .pointer("/variables/sort/sortBy")
      .and_then(serde_json::Value::as_str),
    Some("TOP_ALL_TIME")
  );
  assert_eq!(read_discovery_tags(None), Vec::<String>::new());
  assert_eq!(
    read_discovery_tags(Some(&serde_json::json!([123, "  ", "ok", "ok"]))).len(),
    1
  );

  assert!(parse_seventv_page("bad", CdnOrigin::AbsoluteCdn).is_err());
  assert!(parse_seventv_page(r#"{"errors":[]}"#, CdnOrigin::AbsoluteCdn).is_err());
  assert!(parse_seventv_page(r#"{"data":{}}"#, CdnOrigin::AbsoluteCdn).is_err());

  let demo_json = r#"[{"name":" Wave ","source":" 7TV ","image":"emotes/wave.png","animated":false,"zeroWidth":true}]"#;
  let demo = parse_catalog_snapshot(demo_json, CatalogParseMode::Demo)?;
  let first = demo.first().ok_or("missing demo emote")?;
  assert_eq!(first.name, "Wave");
  assert!(first.overlaying);
  assert_eq!(first.compose_token.as_deref(), Some("Wave"));
  assert!(parse_catalog_snapshot("{}", CatalogParseMode::Demo).is_err());
  assert!(parse_catalog_snapshot("[1]", CatalogParseMode::Demo).is_err());
  assert!(
    parse_catalog_snapshot(
      r#"[{"name":"A","source":"7TV","image":"../bad.png","animated":false}]"#,
      CatalogParseMode::Demo
    )
    .is_err()
  );
  assert!(
    parse_catalog_snapshot(
      r#"[{"name":"A","source":"7TV","image":"/7tv-cdn/emote/1/2x.webp","animated":false,"composeToken":"B"}]"#,
      CatalogParseMode::Server
    )
    .is_err()
  );
  assert!(parse_server_catalog("not-json").is_err());
  assert_eq!(
    parse_server_catalog(r#"{"message":"denied"}"#)
      .err()
      .as_deref(),
    Some("denied")
  );
  assert!(parse_server_catalog(r#"{"message":"ok","emotes":[]}"#).is_ok());
  Ok(())
}

#[test]
fn discovery_resolution_and_cache_eviction_work() -> TestResult {
  let emote = CatalogEmote {
    name: "KEKW".to_owned(),
    source: "7TV".to_owned(),
    image: "/7tv-cdn/emote/0123456789abcdef01234567/2x.webp".to_owned(),
    preview: None,
    animated: true,
    overlaying: false,
    tags: vec!["laugh".to_owned()],
    added: true,
    seven_tv_id: Some("0123456789abcdef01234567".to_owned()),
    compose_token: Some("KEKW".to_owned()),
  };
  let disc = DiscoveryEmote {
    id: "0123456789abcdef01234567".to_owned(),
    name: "KEKW".to_owned(),
    image: "/7tv-cdn/emote/0123456789abcdef01234567/2x.webp".to_owned(),
    preview: None,
    animated: true,
    overlay: false,
    tags: vec![],
  };
  let resolved = resolve_discovery_against_catalog(std::slice::from_ref(&disc), &[emote], true);
  let first = resolved.first().ok_or("missing resolved")?;
  assert!(first.added);
  assert_eq!(first.compose_token.as_deref(), Some("KEKW"));

  let resolved_fallback = resolve_discovery_against_catalog(&[disc], &[], true);
  let second = resolved_fallback.first().ok_or("missing fallback")?;
  assert!(!second.added);
  assert_eq!(
    second.compose_token.as_deref(),
    Some("7tv:0123456789abcdef01234567")
  );

  let mut cache = DiscoveryCache::new(120, 2);
  for idx in 0_u64..3 {
    let ticket = cache.begin_request();
    assert_eq!(cache.ticket(), ticket);
    let key = DiscoveryCacheKey::from_filter(
      DiscoveryMode::Trending,
      &EmoteFilter {
        query: format!("q{idx}"),
        ..EmoteFilter::default()
      },
    );
    let _ = cache.apply_page(
      ticket,
      key,
      1,
      &DiscoveryPage {
        page_count: 2,
        emotes: vec![DiscoveryEmote {
          id: format!("id{idx}"),
          name: format!("n{idx}"),
          image: "/7tv-cdn/e/2x.webp".to_owned(),
          preview: None,
          animated: false,
          overlay: false,
          tags: vec![],
        }],
      },
      100 + idx,
    );
  }
  assert!(cache.has_more());
  assert_eq!(cache.active_page(), 1);
  assert_eq!(cache.active_emotes().len(), 1);
  let evicted_key = DiscoveryCacheKey::from_filter(
    DiscoveryMode::Trending,
    &EmoteFilter {
      query: "q0".to_owned(),
      ..EmoteFilter::default()
    },
  );
  assert!(cache.try_apply_cached(&evicted_key, 105).is_none());
  cache.clear();
  Ok(())
}

#[test]
fn catalog_sync_and_watch_handle_urls_backoff_and_edges() {
  assert_eq!(
    watch_ws_url("https://botge.example.com/").ok().as_deref(),
    Some("wss://botge.example.com/app/v1/catalog/ws")
  );
  assert_eq!(
    socket_ws_url("http://127.0.0.1:3080/prefix", "app/v1/game/ws")
      .ok()
      .as_deref(),
    Some("ws://127.0.0.1:3080/prefix/app/v1/game/ws")
  );
  assert!(watch_ws_url("ftp://botge.example.com").is_err());
  assert!(watch_ws_url("not-a-url").is_err());

  for (attempt, secs) in [(0, 1), (1, 2), (2, 4), (3, 8), (4, 16), (5, 30), (20, 30)] {
    assert_eq!(watch_delay_secs(attempt), secs);
    assert_eq!(watch_delay_ms(attempt), secs * 1000);
  }

  let mut watch = WatchReducer::new();
  assert_eq!(watch.status(), WatchStatus::Idle);
  assert_eq!(watch.reconnect_attempt(), 0);
  assert!(!watch.connected_before());
  assert_eq!(
    watch.step(WatchEventInput::Start).effects,
    vec![WatchEffect::FetchTicket]
  );
  assert_eq!(
    watch
      .step(WatchEventInput::TicketIssued {
        ticket: "t1".to_owned()
      })
      .effects,
    vec![WatchEffect::OpenSocket]
  );
  assert_eq!(
    watch.step(WatchEventInput::SocketOpen).effects,
    vec![WatchEffect::SendWatch {
      ticket: "t1".to_owned()
    }]
  );
  assert_eq!(
    watch
      .step(WatchEventInput::Frame(WatchEvent::Watching))
      .effects,
    vec![]
  );
  assert!(watch.connected_before());
  assert_eq!(
    watch.step(WatchEventInput::Stop).effects,
    vec![WatchEffect::CloseSocket]
  );
  assert_eq!(watch.status(), WatchStatus::Stopped);

  let mut sync = CatalogSyncState::new();
  assert!(sync.select_guild("111"));
  assert_eq!(sync.guild_id(), Some("111"));
  assert_eq!(sync.catalog(), None);
  assert_eq!(sync.loaded_epoch(), None);
  assert!(sync.needs_refresh());
  let epoch = sync.begin_catalog_load();
  let page = CatalogPage {
    message: "ok".to_owned(),
    emotes: vec![],
    can_manage_emotes: true,
    can_compose_discovery: false,
  };
  assert!(!sync.apply_catalog_page(epoch - 1, page.clone()));
  assert!(sync.apply_catalog_page(epoch, page));
  assert!(!sync.needs_refresh());
  assert_eq!(sync.loaded_epoch(), Some(epoch));
  assert_eq!(
    sync.step_watch(WatchEventInput::Start).status,
    WatchStatus::Connecting
  );
  assert_ne!(
    sync
      .step_watch(WatchEventInput::TicketIssued {
        ticket: "t".to_owned()
      })
      .effects,
    vec![]
  );
  drop(sync.step_watch(WatchEventInput::SocketOpen));
  drop(sync.step_watch(WatchEventInput::Frame(WatchEvent::Watching)));
  drop(sync.step_watch(WatchEventInput::Frame(WatchEvent::Changed)));
  assert!(sync.needs_refresh());

  for idx in 0..MAX_BATCH_EMOTES {
    assert!(sync.toggle_select(&format!("id-{idx}")));
  }
  assert!(!sync.toggle_select("overflow"));
  let summary = sync.apply_batch_result(&[EmoteChange {
    emote_id: "id-0".to_owned(),
    ok: true,
    message: "ok".to_owned(),
  }]);
  assert_eq!(summary.succeeded, 1);
  assert_eq!(summary.failed, 0);
  assert_eq!(summary.remaining_selected.len(), MAX_BATCH_EMOTES - 1);

  assert!(sync.request_navigation("222"));
  assert_eq!(sync.pending_nav(), None);
  assert_eq!(sync.selected_ids(), Vec::<String>::new());
}

#[test]
fn guess_helpers_and_state_machine_cover_all_branches() -> TestResult {
  assert_eq!(format_hint_slots(None), "");
  assert_eq!(format_hint_slots(Some("   ")), "");
  assert_eq!(format_hint_slots(Some("😀_")), "😀 _");
  assert_eq!(limited_guess(Some(GamePhase::Round), None, "abc"), "abc");

  assert_eq!(reconnect_delay_ms(0, 3), Some(1000));
  assert_eq!(reconnect_delay_ms(2, 3), Some(4000));
  assert_eq!(reconnect_delay_ms(3, 3), None);
  assert_eq!(reconnect_delay_ms(0, 0), None);

  let snap = GameSnapshot {
    phase: GamePhase::Round,
    round: 1,
    rounds: 3,
    round_ms: 20_000,
    image: Some("tok".to_owned()),
    remaining_ms: Some(10_000),
    hint: Some("___".to_owned()),
    answer: None,
    winner: None,
    points: None,
    players: vec![
      GameScore {
        id: "1".to_owned(),
        score: 10,
      },
      GameScore {
        id: "2".to_owned(),
        score: 5,
      },
    ],
    guesses: vec![],
    notice: None,
  };
  assert_eq!(snap.limited_guess("abcd"), "abc");
  assert!((GameSnapshot::blur_radius(0.0, 0.0) - 3.0).abs() < 1e-9);
  assert!((GameSnapshot::blur_radius(f64::NAN, 10.0) - 3.0).abs() < 1e-9);

  let mut guess = GuessState::default();
  assert_eq!(guess.max_auto_reconnect(), 3);
  assert_eq!(guess.leave(), vec![]);
  assert_eq!(
    guess.begin_join("app-ABC"),
    vec![GuessEffect::Connect {
      room: "app-ABC".to_owned()
    }]
  );
  guess.joined("app-ABC", Some("42".to_owned()));
  assert_eq!(guess.user_id(), Some("42"));
  assert_eq!(guess.room(), Some("app-ABC"));
  assert_eq!(guess.prepare_submit(), None);
  assert_eq!(
    guess.on_message(
      2,
      GameMessage::State {
        state: Box::new(snap.clone())
      }
    ),
    vec![]
  );
  guess.set_draft(&"a".repeat(MAX_GUESS_BYTES + 1));
  assert_eq!(guess.draft(), "aaa");
  assert_eq!(guess.prepare_submit().as_deref(), Some("aaa"));
  assert_eq!(
    guess.on_message(
      2,
      GameMessage::State {
        state: Box::new(GameSnapshot { hint: None, ..snap })
      }
    ),
    vec![]
  );
  guess.set_draft(&"a".repeat(MAX_GUESS_BYTES + 1));
  assert_eq!(guess.prepare_submit(), None);
  assert_eq!(
    guess.on_message(
      2,
      GameMessage::Error {
        message: "kicked".to_owned()
      }
    ),
    vec![GuessEffect::CloseSocket]
  );
  assert_eq!(guess.notice(), Some("kicked"));
  assert_eq!(guess.on_disconnect(3, "closed"), None);

  let cmd_json = serde_json::to_string(&GameCommand::Start)?;
  assert_eq!(cmd_json, r#"{"type":"start"}"#);
  Ok(())
}

#[test]
fn catalog_sync_noop_guards_and_errors() {
  let mut watch = WatchReducer::new();
  assert_eq!(
    watch
      .step(WatchEventInput::TicketIssued {
        ticket: "ignored".to_owned()
      })
      .effects,
    vec![]
  );
  assert_eq!(
    watch.step(WatchEventInput::TicketTransientError).effects,
    vec![]
  );
  assert_eq!(watch.step(WatchEventInput::SocketOpen).effects, vec![]);
  assert_eq!(
    watch
      .step(WatchEventInput::Frame(WatchEvent::Watching))
      .effects,
    vec![]
  );
  assert_eq!(
    watch
      .step(WatchEventInput::Frame(WatchEvent::Changed))
      .effects,
    vec![]
  );
  assert_eq!(
    watch
      .step(WatchEventInput::Frame(WatchEvent::Error {
        message: "e".to_owned()
      }))
      .effects,
    vec![]
  );
  assert_eq!(watch.step(WatchEventInput::MalformedFrame).effects, vec![]);
  assert_eq!(watch.step(WatchEventInput::SocketClosed).effects, vec![]);
  assert_eq!(watch.step(WatchEventInput::RetryTimerFired).effects, vec![]);
  assert_eq!(watch.step(WatchEventInput::Stop).effects, vec![]);

  drop(watch.step(WatchEventInput::Start));
  assert_eq!(watch.step(WatchEventInput::Start).effects, vec![]);
  assert_eq!(watch.step(WatchEventInput::SocketOpen).effects, vec![]);
  assert_eq!(
    watch
      .step(WatchEventInput::Frame(WatchEvent::Changed))
      .effects,
    vec![]
  );
  drop(watch.step(WatchEventInput::TicketTransientError));
  assert_eq!(watch.step(WatchEventInput::Stop).effects, vec![]);
}

#[test]
fn discovery_server_parsing_and_cache_edges() -> TestResult {
  let static_overlay = CatalogEmote {
    name: "Hat".to_owned(),
    source: "7TV".to_owned(),
    image: "/7tv-cdn/emote/0123456789abcdef01234567/2x.webp".to_owned(),
    preview: None,
    animated: false,
    overlaying: true,
    tags: vec![],
    added: false,
    seven_tv_id: None,
    compose_token: None,
  };
  assert_eq!(
    synthetic_tags(&static_overlay),
    vec!["7TV", "Static", "Overlaying"]
  );
  assert_eq!(CdnOrigin::AbsoluteCdn.prefix(), "https://cdn.7tv.app");

  let page_json = include_str!("../../../../tests/fixtures/discovery/seventv-page.json");
  let parsed_page = parse_seventv_page(page_json, CdnOrigin::AbsoluteCdn)
    .map_err(|msg| -> Box<dyn std::error::Error> { msg.into() })?;
  assert!(
    parsed_page
      .emotes
      .first()
      .is_some_and(|e| e.image.starts_with("https://cdn.7tv.app/"))
  );

  for bad_demo in [
    r#"[{"name":"A","source":"7TV","image":"no_prefix.png","animated":false}]"#,
    r#"[{"name":"A","source":"7TV","image":"emotes/","animated":false}]"#,
    r#"[{"name":"A","source":"7TV","image":"emotes/a\\b.png","animated":false}]"#,
    r#"[{"name":"A","source":"7TV","image":"emotes/noext","animated":false}]"#,
    r#"[{"name":"A","source":"7TV","image":"emotes/a.svg","animated":false}]"#,
    r#"[{"name":"A","source":"7TV","image":"emotes/bad!stem.png","animated":false}]"#,
  ] {
    assert!(parse_catalog_snapshot(bad_demo, CatalogParseMode::Demo).is_err());
  }

  let valid_server = r#"{"message":"ok","canManageEmotes":true,"canComposeDiscovery":true,"emotes":[{"name":"KEKW","source":"7TV","image":"/7tv-cdn/emote/0123456789abcdef01234567/2x.webp","preview":"/7tv-cdn/emote/0123456789abcdef01234567/4x.webp","animated":true,"overlaying":false,"added":true,"sevenTVId":"0123456789abcdef01234567","composeToken":"KEKW","tags":["laugh"]}]}"#;
  let catalog_page = parse_server_catalog(valid_server)?;
  assert_eq!(catalog_page.emotes.len(), 1);
  assert!(parse_server_catalog("[]").is_err());

  for bad_server in [
    r#"{"emotes":[{"name":"A","source":"7TV","image":"/7tv-cdn/a/2x.webp","animated":false,"preview":"http://evil.test/x.png"}]}"#,
    r#"{"emotes":[{"name":"A","source":"7TV","image":"/7tv-cdn/a/2x.webp","animated":false,"added":"yes"}]}"#,
    r#"{"emotes":[{"name":"A","source":"7TV","image":"/7tv-cdn/a/2x.webp","animated":false,"overlaying":"yes"}]}"#,
    r#"{"emotes":[{"name":"A","source":"Custom","image":"/7tv-cdn/a/2x.webp","animated":false,"sevenTVId":"0123456789abcdef01234567"}]}"#,
    r#"{"emotes":[{"name":"A","source":"7TV","image":"/7tv-cdn/a/2x.webp","animated":false,"sevenTVId":"bad"}]}"#,
    r#"{"emotes":[{"name":"A","source":"7TV","image":"/7tv-cdn/a/2x.webp","animated":false,"composeToken":123}]}"#,
  ] {
    assert!(parse_server_catalog(bad_server).is_err());
  }

  let disc = DiscoveryEmote {
    id: "0123456789abcdef01234567".to_owned(),
    name: "Hat".to_owned(),
    image: "/7tv-cdn/e/2x.webp".to_owned(),
    preview: None,
    animated: false,
    overlay: false,
    tags: vec![],
  };
  let resolved_no_disc = resolve_discovery_against_catalog(&[disc], &[static_overlay], false);
  assert!(
    resolved_no_disc
      .first()
      .is_some_and(|e| e.compose_token.is_none() && !e.added)
  );

  let mut zero_cache = DiscoveryCache::new(60, 0);
  let t = zero_cache.begin_request();
  let key = DiscoveryCacheKey::from_filter(DiscoveryMode::Trending, &EmoteFilter::default());
  let _ = zero_cache.apply_page(t, key, 1, &parsed_page, 10);
  Ok(())
}

#[test]
fn oauth_and_validation_edge_branches() {
  let mut reducer = AuthSessionReducer::default();
  assert_eq!(reducer.sign_out(), None);
  reducer.sign_in(OAuthTokens {
    access_token: "a".to_owned(),
    refresh_token: Some("r".to_owned()),
    expires_at: 1000,
    scope: "identify".to_owned(),
  });
  let epoch = reducer.epoch();
  assert_eq!(
    reducer.complete_refresh(
      epoch + 1,
      OAuthTokens {
        access_token: "b".to_owned(),
        refresh_token: None,
        expires_at: 2000,
        scope: "identify".to_owned(),
      }
    ),
    RefreshCompletion::DiscardedSignedOut
  );
  assert!(!reducer.fail_refresh(epoch, false));
  assert_eq!(reducer.sign_out().as_deref(), Some("a"));

  assert_eq!(
    validate_oauth_callback(
      "https://botge.example/cb?state=s&error=access_denied&error_description=",
      "s"
    ),
    Err(OAuthCallbackError::Denied("access_denied".to_owned()))
  );
  assert_eq!(
    validate_oauth_callback("https://botge.example/cb?state=s&error=", "s"),
    Err(OAuthCallbackError::MissingCode)
  );

  for bad_url in [
    "https://user@example.com",
    "https://:pass@example.com",
    "https://example.com?q=1",
    "https://example.com#frag",
    "unix:/tmp/sock",
    ":not-a-scheme",
    "1abc:rest",
    "http://[::1]:3080",
  ] {
    assert!(normalize_api_base_url(bad_url, ServerUrlPolicy::ExtensionUserInput).is_err());
  }
  assert_eq!(
    normalize_api_base_url(
      "https://example.com/sub/app/v1/",
      ServerUrlPolicy::ExtensionUserInput
    )
    .ok()
    .map(|u| u.base_url),
    Some("https://example.com/sub".to_owned())
  );
  assert_eq!(
    normalize_api_base_url("https://example.com///", ServerUrlPolicy::Strict)
      .ok()
      .map(|u| u.base_url),
    Some("https://example.com".to_owned())
  );
  assert_eq!(border_css_hex("invalid"), None);
  assert_eq!(border_css_hex(""), None);
  assert_eq!(
    resolve_cdn_image_url("/7tv-cdn/", CdnUrlPolicy::PreserveExtension, false),
    None
  );
  assert_eq!(
    resolve_cdn_image_url("/7tv-cdn/a b.png", CdnUrlPolicy::PreserveExtension, false),
    None
  );
  assert_eq!(
    resolve_cdn_image_url(
      "/7tv-cdn/a.png?q=1 2",
      CdnUrlPolicy::PreserveExtension,
      false
    ),
    None
  );
  assert_eq!(
    resolve_cdn_image_url(
      "/7tv-cdn/%2e%2e/a.png",
      CdnUrlPolicy::PreserveExtension,
      false
    ),
    None
  );
  assert_eq!(
    resolve_cdn_image_url("/7tv-cdn/a.avif", CdnUrlPolicy::ForceGifOrPng, false),
    None
  );
  assert_eq!(
    resolve_cdn_image_url("/7tv-cdn/dir.v1/file", CdnUrlPolicy::ForceGifOrPng, false).as_deref(),
    Some("https://cdn.7tv.app/dir.v1/file.png")
  );
  assert_eq!(
    resolve_cdn_image_url("/7tv-cdn/file.webp", CdnUrlPolicy::ForceGifOrPng, true).as_deref(),
    Some("https://cdn.7tv.app/file.gif")
  );
}

proptest! {
  #![proptest_config(ProptestConfig {
    failure_persistence: None,
    cases: 16,
    ..ProptestConfig::default()
  })]

  #[test]
  fn prop_limited_guess_never_exceeds_hint_scalars_in_round(
    hint in "[a-z😀]{0,12}",
    typed in "\\PC{0,32}",
    in_round in any::<bool>(),
  ) {
    let phase = if in_round { Some(GamePhase::Round) } else { Some(GamePhase::Reveal) };
    let out = limited_guess(phase, Some(&hint), &typed);
    if in_round {
      prop_assert!(out.chars().count() <= hint.chars().count());
    } else {
      prop_assert_eq!(out, typed);
    }
  }

  #[test]
  fn prop_catalog_sync_selection_stays_unique_and_bounded(
    ops in prop::collection::vec(0_u8..20, 1..64)
  ) {
    let mut sync = CatalogSyncState::new();
    for id in ops {
      let _ = sync.toggle_select(&format!("e{id}"));
      prop_assert!(sync.selected_ids().len() <= MAX_BATCH_EMOTES);
      let unique: BTreeSet<&str> = sync.selected_ids().iter().map(String::as_str).collect();
      prop_assert_eq!(unique.len(), sync.selected_ids().len());
    }
  }
}
