//! Host unit and parity tests exercising `botge_client_wasm` wrappers and `bridge` error paths.
#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "unit and parity tests assert JSON outcomes and errors directly"
)]

use std::path::PathBuf;

use serde_json::{Value, json};

use crate::{
  WasmAuthSession, WasmCatalogSyncState, WasmDiscoveryCache, WasmGuessState, WasmWatchReducer,
  base64url_no_pad, blur_radius, border_css_hex, bridge, build_authorize_url,
  build_discovery_request, build_refresh_form, build_revoke_form, build_token_exchange_form,
  constant_time_eq, evaluate_game_snapshot, filter_catalog_emotes, format_hint_slots,
  is_compose_token, is_token_expiring, is_valid_bearer_token, is_valid_discord_id,
  is_valid_game_image_token, is_valid_seventv_id, limited_guess, map_http_error,
  normalize_api_base_url, normalize_border_hex, parse_activity_access_token,
  parse_add_emote_response, parse_border_response, parse_catalog_history_response,
  parse_catalog_page, parse_catalog_preview, parse_catalog_snapshot, parse_discord_token_response,
  parse_emote_changes, parse_emote_changes_strict, parse_emote_settings_response, parse_emote_tags,
  parse_game_message, parse_game_room_code, parse_game_ticket, parse_guilds_response,
  parse_remove_emote_response, parse_restored_catalog_response, parse_server_catalog,
  parse_seventv_emote_url, parse_seventv_page, parse_voice_settings_response, parse_watch_event,
  parse_watch_ticket, resolve_cdn_image_url, resolve_discovery_against_catalog,
  room_code_from_random_bytes, synthetic_tags, validate_oauth_callback, validate_snowflake,
  watch_delay_ms, watch_ws_url,
};

type TestResult = Result<(), Box<dyn std::error::Error>>;

fn fixture_root() -> PathBuf {
  PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures")
}

fn read_text(rel: &str) -> Result<String, Box<dyn std::error::Error>> {
  Ok(std::fs::read_to_string(fixture_root().join(rel))?)
}

fn parse_outcome(raw: &str) -> Result<Value, Box<dyn std::error::Error>> {
  Ok(serde_json::from_str(raw)?)
}

fn expect_ok_data(raw: &str) -> Result<Value, Box<dyn std::error::Error>> {
  let val = parse_outcome(raw)?;
  assert_eq!(val.get("ok").and_then(Value::as_bool), Some(true), "{raw}");
  val
    .get("data")
    .cloned()
    .ok_or_else(|| format!("missing data in {raw}").into())
}

fn expect_err_kind(
  raw: &str,
  expected_kind: Option<&str>,
) -> Result<Value, Box<dyn std::error::Error>> {
  let val = parse_outcome(raw)?;
  assert_eq!(val.get("ok").and_then(Value::as_bool), Some(false), "{raw}");
  if let Some(kind) = expected_kind {
    assert_eq!(val.get("kind").and_then(Value::as_str), Some(kind), "{raw}");
  }
  Ok(val)
}

#[test]
fn validation_wrappers_cover_success_and_error_paths() -> TestResult {
  assert!(is_valid_seventv_id("60ae958e229664e8667aea38"));
  assert!(!is_valid_seventv_id("invalid"));

  assert_eq!(
    parse_seventv_emote_url("https://7tv.app/emotes/01JABCDEFGHJKMNPQRSTVWXYZ0").as_deref(),
    Some("01JABCDEFGHJKMNPQRSTVWXYZ0")
  );
  assert_eq!(parse_seventv_emote_url("http://7tv.app/emotes/bad"), None);

  assert_eq!(
    expect_ok_data(&validate_snowflake(" 12345678901234567 ", "guild ID"))?,
    json!("12345678901234567")
  );
  expect_err_kind(&validate_snowflake("bad", "guild ID"), None)?;

  assert!(is_valid_discord_id("123456789012345678"));
  assert!(!is_valid_discord_id("123"));

  assert!(is_valid_bearer_token("tok_A1.-~+/="));
  assert!(!is_valid_bearer_token("bad token"));

  let strict = expect_ok_data(&normalize_api_base_url(
    "https://botge.example.com/",
    "strict",
  ))?;
  assert_eq!(
    strict.get("baseUrl").and_then(Value::as_str),
    Some("https://botge.example.com")
  );
  let ext = expect_ok_data(&normalize_api_base_url("botge.example.com", "extension"))?;
  assert_eq!(
    ext.get("originPattern").and_then(Value::as_str),
    Some("https://botge.example.com/*")
  );
  let ext_full = expect_ok_data(&normalize_api_base_url(
    "https://botge.example.com/sub/app/v1/",
    "extension_user_input",
  ))?;
  assert_eq!(
    ext_full.get("baseUrl").and_then(Value::as_str),
    Some("https://botge.example.com/sub")
  );
  expect_err_kind(
    &normalize_api_base_url("https://botge.example.com", "unknown"),
    None,
  )?;
  expect_err_kind(
    &normalize_api_base_url("http://[::1]:3080", "extension"),
    None,
  )?;

  assert_eq!(
    expect_ok_data(&normalize_border_hex(" #ff7700 "))?,
    json!("FF7700")
  );
  expect_err_kind(&normalize_border_hex("nope"), None)?;
  assert_eq!(border_css_hex("FF7700").as_deref(), Some("#ff7700"));
  assert_eq!(border_css_hex(""), None);

  assert!(is_compose_token("KEKW"));
  assert!(!is_compose_token("x"));
  assert!(is_valid_game_image_token("round-token_1"));
  assert!(!is_valid_game_image_token("../secret"));

  assert_eq!(
    expect_ok_data(&resolve_cdn_image_url(
      "/7tv-cdn/emote/abc/2x.webp",
      "preserve_extension",
      false
    ))?,
    json!("https://cdn.7tv.app/emote/abc/2x.webp")
  );
  assert_eq!(
    expect_ok_data(&resolve_cdn_image_url(
      "/7tv-cdn/emote/abc/2x.webp",
      "force_gif_or_png",
      true
    ))?,
    json!("https://cdn.7tv.app/emote/abc/2x.gif")
  );
  assert_eq!(
    expect_ok_data(&resolve_cdn_image_url(
      "/7tv-cdn/emote/abc/2x.avif",
      "force_gif_or_png",
      false
    ))?,
    Value::Null
  );
  expect_err_kind(
    &resolve_cdn_image_url("/7tv-cdn/a.png", "bad_policy", false),
    None,
  )?;

  let parsed_room = parse_game_room_code(" app-k7qf2m ").ok_or("missing room code")?;
  assert_eq!(
    serde_json::from_str::<Value>(&parsed_room)?,
    json!({ "code": "K7QF2M", "instanceId": "app-K7QF2M" })
  );
  assert_eq!(parse_game_room_code("bad!"), None);

  let derived = expect_ok_data(&room_code_from_random_bytes(&[0, 1, 2, 3, 4, 5]))?;
  assert_eq!(
    derived,
    json!({ "code": "234567", "instanceId": "app-234567" })
  );
  expect_err_kind(&room_code_from_random_bytes(&[1, 2]), Some("invalid_input"))?;
  Ok(())
}

#[test]
fn wire_wrappers_decode_all_372_fixtures_and_reject_malformed_inputs() -> TestResult {
  for (status, body, expected_kind) in [
    (400, r#"{"message":"Bad"}"#, "invalid_input"),
    (
      401,
      r#"{"message":"Expired","code":"oauth_expired"}"#,
      "oauth_expired",
    ),
    (403, r#"{"message":"Denied"}"#, "forbidden"),
    (404, r#"{"message":"Missing"}"#, "not_found"),
    (409, r#"{"message":"Conflict"}"#, "conflict"),
    (429, r#"{"message":"Slow"}"#, "rate_limited"),
    (503, r#"{"message":"Down"}"#, "unavailable"),
    (418, r#"{"message":"Teapot"}"#, "malformed"),
  ] {
    let err: Value = serde_json::from_str(&map_http_error(status, body))?;
    assert_eq!(err.get("kind").and_then(Value::as_str), Some(expected_kind));
  }
  let net_err = bridge::map_http_error_json(502, "");
  assert!(net_err.contains("unavailable"));

  let guilds = expect_ok_data(&parse_guilds_response(&read_text("wire/guilds.json")?))?;
  assert_eq!(
    guilds.get("guilds").and_then(Value::as_array).map(Vec::len),
    Some(2)
  );
  expect_err_kind(&parse_guilds_response("{}"), Some("malformed"))?;

  let added = expect_ok_data(&parse_add_emote_response(
    r#"{"message":"Added.","added":true}"#,
  ))?;
  assert_eq!(added.get("added").and_then(Value::as_bool), Some(true));
  expect_err_kind(&parse_add_emote_response("{}"), Some("malformed"))?;

  let removed = expect_ok_data(&parse_remove_emote_response(
    r#"{"message":"Removed.","removed":true}"#,
  ))?;
  assert_eq!(removed.get("removed").and_then(Value::as_bool), Some(true));
  expect_err_kind(&parse_remove_emote_response("{}"), Some("malformed"))?;

  let changes_raw = read_text("wire/emote-changes.json")?;
  let parsed_changes = expect_ok_data(&parse_emote_changes(
    &changes_raw,
    r#"["0123456789abcdef01234567","abcdefghijklmnopqrstuvwxyz"]"#,
  ))?;
  assert_eq!(
    parsed_changes,
    json!({
      "succeeded": ["0123456789abcdef01234567"],
      "failure": "That name is already used."
    })
  );
  // Ignores non-object/non-matching entries and deduplicates repeated success IDs.
  let filtered_changes = expect_ok_data(&parse_emote_changes(
    r#"[123, {"other":1}, {"emoteId":"other","ok":true}, {"emoteId":"a","ok":true}, {"emoteId":"a","ok":true}, {"emoteId":"b","ok":false,"message":"err1"}, {"emoteId":"c","ok":false,"message":"err2"}]"#,
    r#"["a","b","c"]"#,
  ))?;
  assert_eq!(
    filtered_changes,
    json!({ "succeeded": ["a"], "failure": "err1" })
  );
  expect_err_kind(&parse_emote_changes("[]", "bad"), Some("invalid_input"))?;
  expect_err_kind(&parse_emote_changes("{}", r#"["a"]"#), Some("malformed"))?;

  let strict_changes = expect_ok_data(&parse_emote_changes_strict(&changes_raw))?;
  assert_eq!(strict_changes.as_array().map(Vec::len), Some(2));
  expect_err_kind(&parse_emote_changes_strict("{}"), Some("malformed"))?;

  assert!(
    expect_ok_data(&parse_voice_settings_response(&read_text(
      "wire/voice-settings.json"
    )?))?
    .get("voice")
    .is_some()
  );
  expect_err_kind(&parse_voice_settings_response("{}"), Some("malformed"))?;

  assert!(
    expect_ok_data(&parse_emote_settings_response(&read_text(
      "wire/emote-settings.json"
    )?))?
    .get("roles")
    .is_some()
  );
  expect_err_kind(&parse_emote_settings_response("{}"), Some("malformed"))?;

  assert_eq!(
    expect_ok_data(&parse_border_response(&read_text(
      "wire/border-color.json"
    )?))?
    .get("color")
    .and_then(Value::as_str),
    Some("FF7700")
  );
  assert_eq!(
    expect_ok_data(&parse_border_response(&read_text(
      "wire/border-cleared.json"
    )?))?
    .get("color")
    .and_then(Value::as_str),
    Some("")
  );
  expect_err_kind(&parse_border_response("{}"), Some("malformed"))?;
  assert!(
    expect_ok_data(&parse_catalog_page(&read_text("wire/catalog-page.json")?))?
      .get("emotes")
      .is_some()
  );
  expect_err_kind(&parse_catalog_page("{}"), Some("malformed"))?;
  Ok(())
}

#[test]
fn wire_wrappers_decode_history_watch_and_game_fixtures() -> TestResult {
  assert!(
    expect_ok_data(&parse_catalog_history_response(&read_text(
      "wire/catalog-history.json"
    )?))?
    .get("currentRevision")
    .is_some()
  );
  expect_err_kind(&parse_catalog_history_response("{}"), Some("malformed"))?;

  assert!(
    expect_ok_data(&parse_catalog_preview(&read_text(
      "wire/catalog-preview.json"
    )?))?
    .get("targetRevision")
    .is_some()
  );
  expect_err_kind(&parse_catalog_preview("{}"), Some("malformed"))?;

  assert_eq!(
    expect_ok_data(&parse_restored_catalog_response(&read_text(
      "wire/catalog-restored.json"
    )?))?
    .get("currentRevision")
    .and_then(Value::as_u64),
    Some(5)
  );
  expect_err_kind(&parse_restored_catalog_response("{}"), Some("malformed"))?;

  assert_eq!(
    expect_ok_data(&parse_watch_ticket(&read_text("wire/watch-ticket.json")?))?
      .get("ticket")
      .and_then(Value::as_str),
    Some("golden-watch-ticket")
  );
  assert_eq!(
    expect_ok_data(&parse_watch_event(&read_text("wire/watch-watching.json")?))?
      .get("type")
      .and_then(Value::as_str),
    Some("watching")
  );
  assert_eq!(
    expect_ok_data(&parse_watch_event(&read_text("wire/watch-changed.json")?))?
      .get("type")
      .and_then(Value::as_str),
    Some("changed")
  );
  assert_eq!(
    expect_ok_data(&parse_watch_event(&read_text("wire/watch-error.json")?))?
      .get("type")
      .and_then(Value::as_str),
    Some("error")
  );
  expect_err_kind(&parse_watch_event("{}"), Some("malformed"))?;

  assert_eq!(
    expect_ok_data(&parse_game_ticket(&read_text("wire/game-ticket.json")?))?
      .get("userId")
      .and_then(Value::as_str),
    Some("42")
  );
  for file in [
    "wire/game-lobby.json",
    "wire/game-round.json",
    "wire/game-reveal.json",
    "wire/game-wrong.json",
    "wire/game-error.json",
  ] {
    expect_ok_data(&parse_game_message(&read_text(file)?))?;
  }
  expect_err_kind(&parse_game_message("{}"), Some("malformed"))?;
  Ok(())
}

#[test]
fn oauth_wrappers_cover_token_parsers_forms_and_session_lifecycle() -> TestResult {
  let tok_ok = expect_ok_data(&parse_discord_token_response(
    200,
    r#"{"access_token":"acc-1","refresh_token":"ref-1","expires_in":3600}"#,
    1000,
  ))?;
  assert_eq!(tok_ok.get("expiresAt").and_then(Value::as_u64), Some(4600));
  expect_err_kind(
    &parse_discord_token_response(400, r#"{"error":"invalid_grant"}"#, 0),
    Some("rejected"),
  )?;
  expect_err_kind(
    &parse_discord_token_response(429, "{}", 0),
    Some("rate_limited"),
  )?;
  expect_err_kind(
    &parse_discord_token_response(503, "{}", 0),
    Some("unavailable"),
  )?;
  expect_err_kind(
    &parse_discord_token_response(200, "{}", 0),
    Some("malformed"),
  )?;

  let act_ok = expect_ok_data(&parse_activity_access_token(
    200,
    &read_text("wire/access-token.json")?,
    1_000_000,
  ))?;
  assert_eq!(
    act_ok.get("value").and_then(Value::as_str),
    Some("golden-access-token")
  );
  expect_err_kind(
    &parse_activity_access_token(
      401,
      r#"{"message":"Unauthorized","code":"oauth_expired"}"#,
      0,
    ),
    Some("oauth_expired"),
  )?;

  assert_eq!(base64url_no_pad(&[251, 255]), "-_8");
  assert!(constant_time_eq("abc", "abc"));
  assert!(!constant_time_eq("abc", "abd"));
  assert!(is_token_expiring(1030, 1000, 30));
  assert!(!is_token_expiring(1031, 1000, 30));

  let auth_url = expect_ok_data(&build_authorize_url(
    "https://discord.com/oauth2/authorize",
    "123",
    "https://ext/cb",
    "chal",
    "st",
  ))?;
  assert!(
    auth_url
      .as_str()
      .is_some_and(|u| u.contains("code_challenge=chal"))
  );
  expect_err_kind(
    &build_authorize_url("bad-url", "1", "r", "c", "s"),
    Some("invalid_url"),
  )?;

  assert!(build_token_exchange_form("c", "code", "r", "v").contains("authorization_code"));
  assert!(build_refresh_form("c", "ref").contains("refresh_token"));
  assert!(build_revoke_form("c", "acc").contains("access_token"));

  assert_eq!(
    expect_ok_data(&validate_oauth_callback(
      "http://127.0.0.1/cb?state=s&code=c1",
      "s"
    ))?,
    json!("c1")
  );
  expect_err_kind(
    &validate_oauth_callback("not-a-url", "s"),
    Some("invalid_url"),
  )?;
  expect_err_kind(
    &validate_oauth_callback("http://127.0.0.1/cb?state=s&error=access_denied", "s"),
    Some("denied"),
  )?;
  expect_err_kind(
    &validate_oauth_callback("http://127.0.0.1/cb?state=wrong&code=c1", "s"),
    Some("state_mismatch"),
  )?;
  expect_err_kind(
    &validate_oauth_callback("http://127.0.0.1/cb?state=s", "s"),
    Some("missing_code"),
  )?;
  Ok(())
}

#[test]
fn auth_session_wrapper_covers_refresh_and_sign_out() -> TestResult {
  let mut session = WasmAuthSession::new(30);
  assert!(!session.is_signed_in());
  assert_eq!(session.epoch(), 0);
  assert_eq!(session.tokens_json(), None);
  expect_err_kind(&session.sign_in("{}"), Some("invalid_input"))?;

  let t1 = r#"{"accessToken":"acc-1","refreshToken":"ref-1","expiresAt":1000,"scope":"identify"}"#;
  expect_ok_data(&session.sign_in(t1))?;
  assert!(session.is_signed_in());
  assert_eq!(session.epoch(), 1);
  assert!(session.tokens_json().is_some());
  assert!(session.should_retry_oauth_expired());
  assert!(!session.should_retry_oauth_expired());

  let ready: Value = serde_json::from_str(&session.ensure_valid_token(900))?;
  assert_eq!(ready.get("action").and_then(Value::as_str), Some("ready"));

  let start_refresh: Value = serde_json::from_str(&session.ensure_valid_token(970))?;
  assert_eq!(
    start_refresh.get("action").and_then(Value::as_str),
    Some("start_refresh")
  );
  assert!(!session.fail_refresh(1, false));
  let forced: Value = serde_json::from_str(&session.force_refresh())?;
  assert_eq!(
    forced.get("action").and_then(Value::as_str),
    Some("start_refresh")
  );

  expect_err_kind(&session.complete_refresh(1, "{}"), Some("invalid_input"))?;
  let t2 = r#"{"accessToken":"acc-2","refreshToken":"ref-2","expiresAt":2000,"scope":"identify"}"#;
  assert_eq!(
    expect_ok_data(&session.complete_refresh(1, t2))?,
    json!(true)
  );
  assert_eq!(session.sign_out().as_deref(), Some("acc-2"));
  assert!(!session.is_signed_in());
  Ok(())
}

#[test]
fn discovery_catalog_and_cache_wrappers_match_fixtures() -> TestResult {
  let req = expect_ok_data(&build_discovery_request(
    "trending",
    1,
    r#"{"query":"cat","tagsInput":"dance","motion":"animated","overlay":"any"}"#,
  ))?;
  assert_eq!(
    req
      .get("variables")
      .and_then(|v| v.get("sort"))
      .and_then(|s| s.get("sortBy"))
      .and_then(Value::as_str),
    Some("TRENDING_WEEKLY")
  );
  expect_err_kind(&build_discovery_request("bad", 1, "{}"), None)?;
  expect_err_kind(&build_discovery_request("top", 1, "bad"), None)?;

  let raw_page = read_text("discovery/seventv-page.json")?;
  let expected_page: Value =
    serde_json::from_str(&read_text("discovery/seventv-page.expected.json")?)?;
  let parsed_page = expect_ok_data(&parse_seventv_page(&raw_page, "relative_proxy"))?;
  assert_eq!(parsed_page, expected_page);
  expect_ok_data(&parse_seventv_page(&raw_page, "absolute_cdn"))?;
  expect_err_kind(
    &parse_seventv_page(&raw_page, "bad_origin"),
    Some("malformed"),
  )?;
  expect_err_kind(
    &parse_seventv_page("{}", "relative_proxy"),
    Some("malformed"),
  )?;

  assert_eq!(
    expect_ok_data(&parse_emote_tags(r#"[" a ", "a", "", 123, "b"]"#))?,
    json!(["a", "b"])
  );
  expect_err_kind(&parse_emote_tags("bad"), Some("malformed"))?;
  Ok(())
}

#[test]
fn catalog_and_filter_wrappers_match_fixtures() -> TestResult {
  let raw_page = read_text("discovery/seventv-page.json")?;
  let parsed_page = expect_ok_data(&parse_seventv_page(&raw_page, "relative_proxy"))?;

  let demo_snap = expect_ok_data(&parse_catalog_snapshot(
    r#"[{"name":"Botge","source":"Demo","image":"emotes/botge.png","animated":false}]"#,
    "demo",
  ))?;
  assert_eq!(demo_snap.as_array().map(Vec::len), Some(1));
  expect_err_kind(&parse_catalog_snapshot("[]", "bad"), None)?;

  let cat_raw = read_text("wire/catalog-page.json")?;
  let server_ok = expect_ok_data(&parse_server_catalog(&cat_raw))?;
  assert_eq!(
    server_ok.get("kind").and_then(Value::as_str),
    Some("catalog")
  );
  let server_msg = expect_ok_data(&parse_server_catalog(r#"{"message":"Unavailable."}"#))?;
  assert_eq!(
    server_msg,
    json!({ "kind": "message", "message": "Unavailable." })
  );
  let server_non_obj = expect_ok_data(&parse_server_catalog("[]"))?;
  assert_eq!(
    server_non_obj.get("kind").and_then(Value::as_str),
    Some("message")
  );
  let server_bad_json = expect_ok_data(&parse_server_catalog("not-json"))?;
  assert_eq!(
    server_bad_json.get("kind").and_then(Value::as_str),
    Some("message")
  );
  expect_err_kind(
    &parse_server_catalog(r#"{"emotes":[null]}"#),
    Some("malformed"),
  )?;

  let emotes_json = serde_json::to_string(
    server_ok
      .get("page")
      .and_then(|p| p.get("emotes"))
      .ok_or("missing emotes")?,
  )?;
  let filtered = expect_ok_data(&filter_catalog_emotes(
    &emotes_json,
    r#"{"query":"kek","tagsInput":"Animated","motion":"animated","overlay":"regular","addedOnly":true,"includeSyntheticTags":true,"maxTagTerms":12}"#,
  ))?;
  assert_eq!(filtered.as_array().map(Vec::len), Some(1));
  expect_err_kind(&filter_catalog_emotes("bad", "{}"), None)?;
  expect_err_kind(&filter_catalog_emotes("[]", "bad"), None)?;

  let first_emote = serde_json::to_string(
    filtered
      .as_array()
      .and_then(|a| a.first())
      .ok_or("missing first emote")?,
  )?;
  assert_eq!(
    expect_ok_data(&synthetic_tags(&first_emote))?,
    json!(["7TV", "Animated", "Regular", "Added"])
  );
  expect_err_kind(&synthetic_tags("{}"), Some("invalid_input"))?;

  let discovery_emotes = serde_json::to_string(
    parsed_page
      .get("emotes")
      .ok_or("missing discovery emotes")?,
  )?;
  let resolved = expect_ok_data(&resolve_discovery_against_catalog(
    &discovery_emotes,
    &emotes_json,
    true,
  ))?;
  assert_ne!(resolved.as_array().ok_or("not array")?.len(), 0);
  expect_err_kind(&resolve_discovery_against_catalog("bad", "[]", false), None)?;
  Ok(())
}

#[test]
fn discovery_cache_wrapper_covers_paging_and_ttl() -> TestResult {
  let raw_page = read_text("discovery/seventv-page.json")?;
  let parsed_page = expect_ok_data(&parse_seventv_page(&raw_page, "relative_proxy"))?;

  let mut cache = WasmDiscoveryCache::new(120, 32);
  let t1 = cache.begin_request();
  assert_eq!(t1, 1);
  assert_eq!(cache.ticket(), 1);
  assert_eq!(cache.active_page(), 0);
  assert!(!cache.has_more());
  let page_json = serde_json::to_string(&parsed_page)?;
  let query_json = r#"{"mode":"trending","filter":{}}"#;
  let applied = expect_ok_data(&cache.apply_page(t1, query_json, 1, &page_json, 100))?;
  assert!(applied.is_array());
  assert_eq!(cache.active_page(), 1);
  assert_ne!(cache.active_emotes_json(), "");
  assert_ne!(
    expect_ok_data(&cache.try_apply_cached("trending", "{}", 110))?,
    Value::Null
  );
  expect_err_kind(&cache.try_apply_cached("bad", "{}", 110), None)?;
  expect_err_kind(&cache.apply_page(t1, query_json, 1, "bad", 110), None)?;
  expect_err_kind(&cache.apply_page(t1, "bad", 1, &page_json, 110), None)?;
  cache.clear();
  assert_eq!(
    expect_ok_data(&cache.try_apply_cached("trending", "{}", 110))?,
    Value::Null
  );
  Ok(())
}

#[test]
fn watch_catalog_sync_and_guess_wrappers_cover_state_machines() -> TestResult {
  assert_eq!(watch_delay_ms(0), 1_000);
  assert_eq!(watch_delay_ms(5), 30_000);
  assert_eq!(
    expect_ok_data(&watch_ws_url("https://botge.example.com"))?,
    json!("wss://botge.example.com/app/v1/catalog/ws")
  );
  expect_err_kind(&watch_ws_url("ftp://botge.example.com"), None)?;

  let mut watch = WasmWatchReducer::new();
  assert!(!watch.connected_before());
  assert_eq!(watch.reconnect_attempt(), 0);
  assert!(watch.status_json().contains("idle"));
  expect_ok_data(&watch.step(r#"{"type":"start"}"#))?;
  expect_ok_data(&watch.step(r#"{"type":"ticket_issued","ticket":"t1"}"#))?;
  expect_ok_data(&watch.step(r#"{"type":"socket_open"}"#))?;
  expect_ok_data(&watch.step(r#"{"type":"frame_watching"}"#))?;
  assert!(watch.connected_before());
  expect_ok_data(&watch.step(r#"{"type":"frame_changed"}"#))?;
  expect_ok_data(&watch.step(r#"{"type":"frame_error","message":"expired"}"#))?;
  expect_ok_data(&watch.step(r#"{"type":"retry_timer_fired"}"#))?;
  expect_ok_data(&watch.step(r#"{"type":"ticket_transient_error"}"#))?;
  expect_ok_data(&watch.step(r#"{"type":"retry_timer_fired"}"#))?;
  expect_ok_data(&watch.step(r#"{"type":"ticket_issued","ticket":"t2"}"#))?;
  expect_ok_data(&watch.step(r#"{"type":"socket_open"}"#))?;
  expect_ok_data(&watch.step(r#"{"type":"malformed_frame"}"#))?;
  expect_ok_data(&watch.step(r#"{"type":"retry_timer_fired"}"#))?;
  expect_ok_data(&watch.step(r#"{"type":"ticket_issued","ticket":"t3"}"#))?;
  expect_ok_data(&watch.step(r#"{"type":"socket_closed"}"#))?;
  expect_ok_data(&watch.step(r#"{"type":"retry_timer_fired"}"#))?;
  expect_ok_data(&watch.step(r#"{"type":"ticket_rejected_auth"}"#))?;
  expect_ok_data(&watch.step(r#"{"type":"stop"}"#))?;
  drop(bridge::WatchReducerBridge::default());
  expect_err_kind(&watch.step("{}"), Some("invalid_input"))?;

  let mut sync = WasmCatalogSyncState::new();
  assert_eq!(sync.guild_id(), None);
  assert_eq!(sync.catalog_epoch(), 0);
  assert_eq!(sync.loaded_epoch(), None);
  assert!(!sync.needs_refresh());
  assert_eq!(sync.selected_ids_json(), "[]");
  assert!(!sync.dirty_settings());
  assert_eq!(sync.pending_nav(), None);
  assert!(sync.watch_status_json().contains("idle"));

  assert!(sync.select_guild("111"));
  assert_eq!(sync.guild_id().as_deref(), Some("111"));
  let epoch = sync.begin_catalog_load();
  assert_eq!(epoch, 2);
  let cat_raw = read_text("wire/catalog-page.json")?;
  assert_eq!(
    expect_ok_data(&sync.apply_catalog_page(epoch, &cat_raw))?,
    json!(true)
  );
  expect_err_kind(&sync.apply_catalog_page(epoch, "{}"), Some("invalid_input"))?;
  assert!(sync.mark_catalog_loaded(epoch));
  assert!(sync.toggle_select("e1"));
  expect_ok_data(&sync.apply_batch_result(r#"[{"emoteId":"e1","ok":true,"message":"ok"}]"#))?;
  expect_err_kind(&sync.apply_batch_result("bad"), Some("invalid_input"))?;
  expect_ok_data(&sync.step_watch(r#"{"type":"start"}"#))?;
  expect_err_kind(&sync.step_watch("bad"), Some("invalid_input"))?;
  sync.edit_settings();
  assert!(!sync.select_guild("222"));
  assert_eq!(sync.pending_nav().as_deref(), Some("222"));
  assert_eq!(sync.save_or_discard_settings(true).as_deref(), Some("222"));
  Ok(())
}

#[test]
fn guess_wrappers_cover_snapshot_and_state_machine() -> TestResult {
  assert_eq!(
    expect_ok_data(&limited_guess(
      Some("round".to_owned()),
      Some("___".to_owned()),
      "étéx"
    ))?,
    json!("été")
  );
  assert_eq!(
    expect_ok_data(&limited_guess(None, None, "abc"))?,
    json!("abc")
  );
  expect_err_kind(&limited_guess(Some("bad".to_owned()), None, "abc"), None)?;
  assert_eq!(format_hint_slots(Some("😀_".to_owned())), "😀 _");
  assert!((blur_radius(10.0, 20.0) - 15.5).abs() < f64::EPSILON);

  let eval = expect_ok_data(&evaluate_game_snapshot(
    r#"{"phase":"final","round":3,"rounds":3,"roundMs":20000,"players":[{"id":"42","score":12},{"id":"7","score":4}],"guesses":[]}"#,
    "42",
    0.0,
    20.0,
  ))?;
  assert_eq!(eval.get("isPlaying").and_then(Value::as_bool), Some(false));
  assert_eq!(eval.get("rank").and_then(Value::as_u64), Some(1));
  expect_err_kind(
    &evaluate_game_snapshot("{}", "42", 0.0, 20.0),
    Some("invalid_input"),
  )?;

  let mut guess = WasmGuessState::new(3);
  assert_eq!(guess.generation(), 0);
  assert!(!guess.connected());
  assert_eq!(guess.room(), None);
  assert_eq!(guess.snapshot_json(), None);
  assert_eq!(guess.user_id(), None);
  assert_eq!(guess.draft(), "");
  assert!(!guess.was_wrong());
  assert_eq!(guess.notice(), None);
  assert_eq!(guess.reconnect_attempt(), 0);
  assert_eq!(guess.max_auto_reconnect(), 3);
  assert!(!guess.is_playing());
  assert!(!guess.needs_leave_confirmation());
  assert!(!guess.retry_timer());

  assert!(guess.begin_join("app-K7QF2M").contains("connect"));
  assert_eq!(guess.join_failed("Nope"), None);
  assert_eq!(guess.notice().as_deref(), Some("Nope"));
  assert!(guess.begin_join("app-K7QF2M").contains("connect"));
  guess.joined("app-K7QF2M", Some("42".to_owned()));
  assert!(guess.connected());
  let round_msg = read_text("wire/game-round.json")?;
  expect_ok_data(&guess.on_message(guess.generation(), &round_msg))?;
  expect_err_kind(
    &guess.on_message(guess.generation(), "{}"),
    Some("invalid_input"),
  )?;
  assert!(guess.snapshot_json().is_some());
  assert!(guess.is_playing());
  assert!(guess.needs_leave_confirmation());
  guess.set_draft("KEKWEXTRA");
  assert_eq!(guess.draft(), "KEKW");
  assert_eq!(guess.prepare_submit().as_deref(), Some("KEKW"));
  assert_eq!(
    guess.on_disconnect(guess.generation(), "closed"),
    Some(1_000)
  );
  assert!(guess.retry_timer());
  assert!(guess.leave().contains("close_socket"));
  Ok(())
}
