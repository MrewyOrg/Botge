//! Unit and parity tests for `botge_client_uniffi` and its pure-safe bridge.
#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "unit and parity tests assert outcomes and parity vectors directly"
)]

use std::path::PathBuf;

use botge_client_core::{
  discovery::{CatalogParseMode as CoreCatalogParseMode, DiscoveryMode as CoreDiscoveryMode},
  oauth::{OAuthCallbackError, TokenError},
  validation::{
    CdnUrlPolicy as CoreCdnUrlPolicy, ServerUrlPolicy as CoreServerUrlPolicy, ValidationError,
  },
  wire::{ApiError, ApiErrorKind as CoreApiErrorKind, GamePhase as CoreGamePhase},
};
use serde_json::{Value, json};

use crate::{
  AddEmoteResponse, ApiErrorKind, AuthSessionHandle, BorderResponse, BotgeCoreError, CatalogEdit,
  CatalogHistoryResponse, CatalogPage, CatalogParseMode, CatalogPreview, CatalogRevision,
  CatalogSyncHandle, CdnOrigin, CdnUrlPolicy, ChangeEmoteRequest, ChangeEmotesRequest,
  ConfirmRestoreRequest, DiscoveryCacheHandle, DiscoveryEmote, DiscoveryMode, DiscoveryPage,
  EmoteAction, EmoteChange, EmoteFilter, EmoteSettingsResponse, EnsureTokenOutcome, FormPair,
  GameCommand, GameMessage, GamePhase, GameSnapshot, GameTicket, GuessEffect, GuessStateHandle,
  GuildEmotesPayload, GuildRequest, GuildRole, JoinGameRequest, MatchResult, MotionFilter,
  OAuthCallbackErrorKind, OAuthTokens, OverlayFilter, PreviewRevisionRequest, RemoveEmoteResponse,
  RestoredCatalogResponse, RoomCodeInfo, SaveBorderRequest, SaveEmoteSettingsRequest,
  SaveVoiceSettingsRequest, ServerCatalogOutcome, ServerUrlPolicy, SharedGuild, TokenErrorKind,
  VoiceChannel, VoiceSettings, VoiceSettingsResponse, WatchCommand, WatchEffect, WatchEvent,
  WatchEventInput, WatchReducerHandle, WatchStatus, WatchTicket, base64url_no_pad, border_css_hex,
  bridge::{BridgeError, BridgeOAuthCallbackErrorKind, BridgeTokenErrorKind},
  build_authorize_url, build_discovery_request, build_refresh_form, build_revoke_form,
  build_token_exchange_form, constant_time_eq, discord_id, discovery_emote_to_catalog,
  encode_change_emote_request, encode_change_emotes_request, encode_confirm_restore_request,
  encode_game_command, encode_guild_request, encode_join_game_request,
  encode_preview_revision_request, encode_save_border_request, encode_save_emote_settings_request,
  encode_save_voice_settings_request, encode_watch_command, filter_catalog_emotes,
  filter_matches_emote, format_hint_slots, game_snapshot_blur_radius, game_snapshot_is_playing,
  game_snapshot_match_result, game_snapshot_rank_of, is_compose_token, is_token_expiring,
  is_valid_bearer_token, is_valid_game_image_token, is_valid_seventv_id, limited_guess,
  map_http_error, normalize_api_base_url, normalize_border_hex, parse_activity_access_token,
  parse_add_emote_response, parse_border_response, parse_catalog_history_response,
  parse_catalog_page, parse_catalog_preview, parse_catalog_snapshot, parse_discord_token_response,
  parse_emote_changes, parse_emote_changes_strict, parse_emote_settings_response, parse_emote_tags,
  parse_game_message, parse_game_room_code, parse_game_ticket, parse_guilds_response,
  parse_remove_emote_response, parse_restored_catalog_response, parse_server_catalog,
  parse_seventv_emote_url, parse_seventv_page, parse_voice_settings_response, parse_watch_event,
  parse_watch_ticket, reconnect_delay_ms, resolve_cdn_image_url, resolve_discovery_against_catalog,
  room_code_from_random_bytes, socket_ws_url, synthetic_tags, validate_oauth_callback,
  validate_oauth_callback_with_redirect, validate_snowflake, watch_delay_ms, watch_delay_secs,
  watch_ws_url,
};

type TestResult = Result<(), Box<dyn std::error::Error>>;

fn fixture_root() -> PathBuf {
  PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures")
}

fn read_text(rel: &str) -> Result<String, Box<dyn std::error::Error>> {
  Ok(std::fs::read_to_string(fixture_root().join(rel))?)
}

fn read_json(rel: &str) -> Result<Value, Box<dyn std::error::Error>> {
  Ok(serde_json::from_str(&read_text(rel)?)?)
}

fn field<'a>(value: &'a Value, key: &str) -> Result<&'a Value, Box<dyn std::error::Error>> {
  value
    .get(key)
    .ok_or_else(|| format!("missing key `{key}`").into())
}

fn arr<'a>(value: &'a Value, key: &str) -> Result<&'a Vec<Value>, Box<dyn std::error::Error>> {
  field(value, key)?
    .as_array()
    .ok_or_else(|| format!("key `{key}` is not an array").into())
}

fn req_str<'a>(value: &'a Value, key: &str) -> Result<&'a str, Box<dyn std::error::Error>> {
  field(value, key)?
    .as_str()
    .ok_or_else(|| format!("key `{key}` is not a string").into())
}

fn opt_str<'a>(value: &'a Value, key: &str) -> Option<&'a str> {
  value.get(key).and_then(Value::as_str)
}

fn req_bool(value: &Value, key: &str) -> Result<bool, Box<dyn std::error::Error>> {
  field(value, key)?
    .as_bool()
    .ok_or_else(|| format!("key `{key}` is not a bool").into())
}

fn req_u64(value: &Value, key: &str) -> Result<u64, Box<dyn std::error::Error>> {
  field(value, key)?
    .as_u64()
    .ok_or_else(|| format!("key `{key}` is not a u64").into())
}

fn req_f64(value: &Value, key: &str) -> Result<f64, Box<dyn std::error::Error>> {
  field(value, key)?
    .as_f64()
    .ok_or_else(|| format!("key `{key}` is not an f64").into())
}

#[test]
fn validation_ids_urls_and_borders_match_parity_fixtures() -> TestResult {
  let vectors = read_json("parity/validation-vectors.json")?;
  for item in arr(&vectors, "sevenTvIds")? {
    let id = req_str(item, "id")?;
    assert_eq!(is_valid_seventv_id(id.to_owned()), req_bool(item, "valid")?);
  }
  for item in arr(&vectors, "sevenTvUrls")? {
    let url = req_str(item, "url")?;
    let expected = opt_str(item, "expectedId").map(str::to_owned);
    assert_eq!(parse_seventv_emote_url(url.to_owned()), expected);
  }
  for item in arr(&vectors, "snowflakes")? {
    let raw = req_str(item, "raw")?;
    let valid = req_bool(item, "valid")?;
    let res = validate_snowflake(raw.to_owned(), "guild ID".to_owned());
    assert_eq!(res.is_ok(), valid);
    if let Some(trimmed) = opt_str(item, "trimmed") {
      assert_eq!(res?, trimmed);
    }
  }
  assert_eq!(
    discord_id("123456789012345678".to_owned()),
    Some(123_456_789_012_345_678)
  );
  assert_eq!(discord_id("0".to_owned()), None);

  let server_urls = field(&vectors, "serverUrls")?;
  for item in arr(server_urls, "strict")? {
    let raw = req_str(item, "raw")?;
    let res = normalize_api_base_url(raw.to_owned(), ServerUrlPolicy::Strict);
    match opt_str(item, "expected") {
      Some(expected) => assert_eq!(res?.base_url, expected),
      None => assert!(matches!(res, Err(BotgeCoreError::Validation { .. }))),
    }
  }
  for item in arr(server_urls, "extension")? {
    let raw = req_str(item, "raw")?;
    let res = normalize_api_base_url(raw.to_owned(), ServerUrlPolicy::ExtensionUserInput);
    let expected = field(item, "expected")?;
    if expected.is_null() {
      assert!(matches!(res, Err(BotgeCoreError::Validation { .. })));
    } else {
      let norm = res?;
      assert_eq!(norm.base_url, req_str(expected, "baseUrl")?);
      assert_eq!(norm.origin_pattern, req_str(expected, "originPattern")?);
    }
  }
  for item in arr(&vectors, "borderHexes")? {
    let raw = req_str(item, "raw")?;
    let res = normalize_border_hex(raw.to_owned());
    match opt_str(item, "expected") {
      Some(expected) => assert_eq!(res?, expected),
      None => assert!(matches!(res, Err(BotgeCoreError::Validation { .. }))),
    }
    assert_eq!(
      border_css_hex(raw.to_owned()).as_deref(),
      opt_str(item, "cssHex")
    );
  }
  Ok(())
}

#[test]
fn validation_tokens_cdn_room_codes_and_errors_match_parity_fixtures() -> TestResult {
  let vectors = read_json("parity/validation-vectors.json")?;
  for item in arr(&vectors, "bearerTokens")? {
    assert_eq!(
      is_valid_bearer_token(req_str(item, "raw")?.to_owned()),
      req_bool(item, "valid")?
    );
  }
  for item in arr(&vectors, "composeTokens")? {
    assert_eq!(
      is_compose_token(req_str(item, "token")?.to_owned()),
      req_bool(item, "valid")?
    );
  }
  for item in arr(&vectors, "gameImageTokens")? {
    assert_eq!(
      is_valid_game_image_token(req_str(item, "token")?.to_owned()),
      req_bool(item, "valid")?
    );
  }

  let cdn_urls = field(&vectors, "cdnUrls")?;
  for (key, policy) in [
    ("preserveExtension", CdnUrlPolicy::PreserveExtension),
    ("forceGifOrPng", CdnUrlPolicy::ForceGifOrPng),
  ] {
    for item in arr(cdn_urls, key)? {
      let path = req_str(item, "path")?;
      let animated = req_bool(item, "animated")?;
      assert_eq!(
        resolve_cdn_image_url(path.to_owned(), policy, animated).as_deref(),
        opt_str(item, "expected")
      );
    }
  }

  let room_codes = field(&vectors, "roomCodes")?;
  for item in arr(room_codes, "parse")? {
    let parsed = parse_game_room_code(req_str(item, "raw")?.to_owned());
    match opt_str(item, "code") {
      Some(code) => assert_eq!(
        parsed,
        Some(RoomCodeInfo {
          code: code.to_owned(),
          instance_id: req_str(item, "instanceId")?.to_owned(),
        })
      ),
      None => assert_eq!(parsed, None),
    }
  }
  for item in arr(room_codes, "fromBytes")? {
    let bytes: Vec<u8> = arr(item, "bytes")?
      .iter()
      .filter_map(|v| v.as_u64().and_then(|n| u8::try_from(n).ok()))
      .collect();
    let info = room_code_from_random_bytes(bytes)?;
    assert_eq!(info.code, req_str(item, "code")?);
    assert_eq!(info.instance_id, req_str(item, "instanceId")?);
  }
  assert!(matches!(
    room_code_from_random_bytes(vec![1, 2, 3]),
    Err(BotgeCoreError::Validation { .. })
  ));

  for item in arr(&vectors, "guessLimits")? {
    let phase = match req_str(item, "phase")? {
      "round" => Some(GamePhase::Round),
      "reveal" => Some(GamePhase::Reveal),
      other => return Err(format!("unexpected phase {other}").into()),
    };
    let hint = opt_str(item, "hint").map(str::to_owned);
    let typed = req_str(item, "typed")?.to_owned();
    assert_eq!(
      limited_guess(phase, hint.clone(), typed),
      req_str(item, "expected")?
    );
    assert_eq!(format_hint_slots(hint), req_str(item, "formattedHint")?);
  }
  assert_error_conversions();
  Ok(())
}

fn assert_error_conversions() {
  let err_cases = [
    BridgeError::from(ValidationError::new("bad")),
    BridgeError::from(ApiError::new(CoreApiErrorKind::Conflict, "dup")),
    BridgeError::from(TokenError::Rejected("rej".to_owned())),
    BridgeError::from(TokenError::RateLimited("rl".to_owned())),
    BridgeError::from(TokenError::Unavailable("unavail".to_owned())),
    BridgeError::from(TokenError::Malformed("mal".to_owned())),
    BridgeError::from(OAuthCallbackError::InvalidUrl("url".to_owned())),
    BridgeError::from(OAuthCallbackError::Denied("denied".to_owned())),
    BridgeError::from(OAuthCallbackError::StateMismatch),
    BridgeError::from(OAuthCallbackError::MissingCode),
  ];
  for bridge_err in err_cases {
    let msg = bridge_err.to_string();
    let ffi_err: BotgeCoreError = bridge_err.into();
    assert_eq!(ffi_err.to_string(), msg);
  }
  assert_ne!(
    BridgeTokenErrorKind::Rejected,
    BridgeTokenErrorKind::Malformed
  );
  assert_ne!(
    BridgeOAuthCallbackErrorKind::Denied,
    BridgeOAuthCallbackErrorKind::MissingCode
  );
  assert_ne!(TokenErrorKind::RateLimited, TokenErrorKind::Unavailable);
  assert_ne!(
    OAuthCallbackErrorKind::StateMismatch,
    OAuthCallbackErrorKind::InvalidUrl
  );
  assert_eq!(
    CoreServerUrlPolicy::from(ServerUrlPolicy::Strict),
    CoreServerUrlPolicy::Strict
  );
  assert_eq!(
    CoreCdnUrlPolicy::from(CdnUrlPolicy::ForceGifOrPng),
    CoreCdnUrlPolicy::ForceGifOrPng
  );
  assert_eq!(
    CoreCatalogParseMode::from(CatalogParseMode::Demo),
    CoreCatalogParseMode::Demo
  );
  assert_eq!(
    CoreDiscoveryMode::from(DiscoveryMode::Top),
    CoreDiscoveryMode::Top
  );
  assert_eq!(CoreGamePhase::from(GamePhase::Lobby), CoreGamePhase::Lobby);
}

#[test]
fn wire_decoders_cover_372_fixtures() -> TestResult {
  let err_401 = map_http_error(
    401,
    br#"{"message":"expired","code":"oauth_expired"}"#.to_vec(),
  );
  assert_eq!(err_401.kind, ApiErrorKind::OAuthExpired);
  assert_eq!(
    map_http_error(400, b"{}".to_vec()).kind,
    ApiErrorKind::InvalidInput
  );
  assert_eq!(
    map_http_error(403, b"{}".to_vec()).kind,
    ApiErrorKind::Forbidden
  );
  assert_eq!(
    map_http_error(404, b"{}".to_vec()).kind,
    ApiErrorKind::NotFound
  );
  assert_eq!(
    map_http_error(409, b"{}".to_vec()).kind,
    ApiErrorKind::Conflict
  );
  assert_eq!(
    map_http_error(429, b"{}".to_vec()).kind,
    ApiErrorKind::RateLimited
  );
  assert_eq!(
    map_http_error(503, b"{}".to_vec()).kind,
    ApiErrorKind::Unavailable
  );
  assert_eq!(
    map_http_error(200, b"{}".to_vec()).kind,
    ApiErrorKind::Malformed
  );
  assert_eq!(
    ApiErrorKind::from(CoreApiErrorKind::Network),
    ApiErrorKind::Network
  );

  let guilds = parse_guilds_response(read_text("wire/guilds.json")?)?;
  let guild: &SharedGuild = guilds.guilds.first().ok_or("missing guild")?;
  assert_ne!(guild.id, "");
  let catalog = parse_catalog_page(read_text("wire/catalog-page.json")?)?;
  assert_ne!(catalog.emotes.len(), 0);

  let added = parse_add_emote_response(r#"{"message":"Added","added":true}"#.to_owned())?;
  assert_eq!(
    added,
    AddEmoteResponse {
      message: "Added".to_owned(),
      added: true,
    }
  );
  let removed = parse_remove_emote_response(r#"{"message":"Removed","removed":true}"#.to_owned())?;
  assert_eq!(
    removed,
    RemoveEmoteResponse {
      message: "Removed".to_owned(),
      removed: true,
    }
  );

  let strict_changes = parse_emote_changes_strict(read_text("wire/emote-changes.json")?)?;
  let requested: Vec<String> = strict_changes.iter().map(|c| c.emote_id.clone()).collect();
  let parsed_changes = parse_emote_changes(read_text("wire/emote-changes.json")?, requested)?;
  assert_ne!(parsed_changes.succeeded.len(), 0);
  let filtered_changes = parse_emote_changes(
    r#"["bad", {"other":1}, {"emoteId":"other","ok":true}, {"emoteId":"e1","ok":true}, {"emoteId":"e1","ok":true}, {"emoteId":"e2","ok":false,"message":"fail1"}, {"emoteId":"e3","ok":false,"message":"fail2"}]"#.to_owned(),
    vec!["e1".to_owned(), "e2".to_owned(), "e3".to_owned()],
  )?;
  assert_eq!(filtered_changes.succeeded, vec!["e1"]);
  assert_eq!(filtered_changes.failure, "fail1");
  assert!(matches!(
    parse_emote_changes("not-json".to_owned(), vec![]),
    Err(BotgeCoreError::Malformed { .. })
  ));
  Ok(())
}

#[test]
fn wire_settings_history_watch_game_and_encoders_work() -> TestResult {
  let voice: VoiceSettingsResponse =
    parse_voice_settings_response(read_text("wire/voice-settings.json")?)?;
  let channel: &VoiceChannel = voice.channels.first().ok_or("channel")?;
  assert_ne!(channel.id, "");
  let emote_settings: EmoteSettingsResponse =
    parse_emote_settings_response(read_text("wire/emote-settings.json")?)?;
  let role: &GuildRole = emote_settings.roles.first().ok_or("role")?;
  assert_ne!(role.id, "");
  let border: BorderResponse = parse_border_response(read_text("wire/border-color.json")?)?;
  assert_ne!(border.color, "");
  let cleared: BorderResponse = parse_border_response(read_text("wire/border-cleared.json")?)?;
  assert_eq!(cleared.color, "");

  let history: CatalogHistoryResponse =
    parse_catalog_history_response(read_text("wire/catalog-history.json")?)?;
  let first_rev: &CatalogRevision = history.revisions.first().ok_or("revision")?;
  assert_ne!(
    format!("{:?}", first_rev.edit),
    format!("{:?}", CatalogEdit::Settings)
  );
  let future_history: CatalogHistoryResponse = parse_catalog_history_response(
    r#"{"currentRevision":1,"revisions":[{"revision":1,"recordedAt":1,"actorId":null,"edit":{"type":"future"}}]}"#
      .to_owned(),
  )?;
  assert_eq!(
    future_history.revisions.first().map(|r| &r.edit),
    Some(&CatalogEdit::Unknown)
  );
  let preview: CatalogPreview = parse_catalog_preview(read_text("wire/catalog-preview.json")?)?;
  assert!(preview.current_revision > 0);
  let restored: RestoredCatalogResponse =
    parse_restored_catalog_response(read_text("wire/catalog-restored.json")?)?;
  assert!(restored.current_revision > 0);

  let watch_ticket: WatchTicket = parse_watch_ticket(read_text("wire/watch-ticket.json")?)?;
  assert_ne!(watch_ticket.ticket, "");
  assert_eq!(
    parse_watch_event(read_text("wire/watch-watching.json")?)?,
    WatchEvent::Watching
  );
  assert_eq!(
    parse_watch_event(read_text("wire/watch-changed.json")?)?,
    WatchEvent::Changed
  );
  assert!(matches!(
    parse_watch_event(read_text("wire/watch-error.json")?)?,
    WatchEvent::Error { .. }
  ));

  let game_ticket: GameTicket = parse_game_ticket(read_text("wire/game-ticket.json")?)?;
  assert_ne!(game_ticket.ticket, "");
  assert!(matches!(
    parse_game_message(read_text("wire/game-lobby.json")?)?,
    GameMessage::State { .. }
  ));
  assert!(matches!(
    parse_game_message(read_text("wire/game-round.json")?)?,
    GameMessage::State { .. }
  ));
  assert!(matches!(
    parse_game_message(read_text("wire/game-reveal.json")?)?,
    GameMessage::State { .. }
  ));
  assert_eq!(
    parse_game_message(read_text("wire/game-wrong.json")?)?,
    GameMessage::Wrong
  );
  assert!(matches!(
    parse_game_message(read_text("wire/game-error.json")?)?,
    GameMessage::Error { .. }
  ));
  assert!(matches!(
    parse_guilds_response("{".to_owned()),
    Err(BotgeCoreError::Malformed { .. })
  ));
  assert!(matches!(
    parse_catalog_page("{".to_owned()),
    Err(BotgeCoreError::Malformed { .. })
  ));

  assert_encoders()
}

fn assert_encoders() -> TestResult {
  assert!(
    encode_guild_request(GuildRequest {
      guild_id: "123".to_owned()
    })?
    .contains("guildId")
  );
  assert!(
    encode_change_emote_request(ChangeEmoteRequest {
      guild_id: "1".to_owned(),
      emote_id: "2".to_owned(),
    })?
    .contains("emoteId")
  );
  assert!(
    encode_change_emotes_request(ChangeEmotesRequest {
      guild_id: "1".to_owned(),
      action: EmoteAction::Remove,
      emote_ids: vec!["2".to_owned()],
    })?
    .contains("remove")
  );
  assert!(
    encode_change_emotes_request(ChangeEmotesRequest {
      guild_id: "1".to_owned(),
      action: EmoteAction::Add,
      emote_ids: vec!["2".to_owned()],
    })?
    .contains("add")
  );
  assert!(
    encode_save_voice_settings_request(SaveVoiceSettingsRequest {
      guild_id: "1".to_owned(),
      voice: VoiceSettings {
        channel_id: Some("2".to_owned()),
        status_enabled: true,
        status_emoji: None,
      },
    })?
    .contains("statusEnabled")
  );
  assert!(
    encode_save_emote_settings_request(SaveEmoteSettingsRequest {
      guild_id: "1".to_owned(),
      emotes: GuildEmotesPayload {
        seven_tv_set: None,
        allow_everyone: true,
        allowed_roles: vec![],
      },
    })?
    .contains("allowEveryone")
  );
  assert!(
    encode_save_border_request(SaveBorderRequest {
      guild_id: "1".to_owned(),
      color: "FF7700".to_owned(),
    })?
    .contains("FF7700")
  );
  assert!(
    encode_preview_revision_request(PreviewRevisionRequest {
      guild_id: "1".to_owned(),
      revision: 3,
    })?
    .contains("revision")
  );
  assert!(
    encode_confirm_restore_request(ConfirmRestoreRequest {
      guild_id: "1".to_owned(),
      revision: 3,
      expected_revision: 4,
    })?
    .contains("expectedRevision")
  );
  assert!(
    encode_join_game_request(JoinGameRequest {
      guild_id: "1".to_owned(),
      instance_id: "app-ABC".to_owned(),
    })?
    .contains("instanceId")
  );
  assert!(
    encode_watch_command(WatchCommand::Watch {
      ticket: "wt".to_owned()
    })?
    .contains("watch")
  );
  assert!(
    encode_game_command(GameCommand::Join {
      ticket: "gt".to_owned()
    })?
    .contains("join")
  );
  assert!(encode_game_command(GameCommand::Start)?.contains("start"));
  assert!(
    encode_game_command(GameCommand::Guess {
      text: "pepe".to_owned()
    })?
    .contains("guess")
  );
  Ok(())
}

#[test]
fn oauth_parsers_and_url_helpers_match_parity_traces() -> TestResult {
  let traces = read_json("parity/oauth-traces.json")?;
  for case in arr(&traces, "tokenResponses")? {
    let status = u16::try_from(req_u64(case, "status")?)?;
    let res = parse_discord_token_response(
      status,
      req_str(case, "body")?.to_owned(),
      req_u64(case, "nowSecs")?,
    );
    let expected = field(case, "expected")?;
    if opt_str(expected, "kind") == Some("ok") {
      let tok = res?;
      assert_eq!(tok.access_token, req_str(expected, "accessToken")?);
      assert_eq!(
        tok.refresh_token.as_deref(),
        opt_str(expected, "refreshToken")
      );
      assert_eq!(tok.expires_at, req_u64(expected, "expiresAt")?);
      assert_eq!(tok.scope, req_str(expected, "scope")?);
    } else {
      let kind = match req_str(expected, "error")? {
        "rejected" => TokenErrorKind::Rejected,
        "rate_limited" => TokenErrorKind::RateLimited,
        "unavailable" => TokenErrorKind::Unavailable,
        "malformed" => TokenErrorKind::Malformed,
        other => return Err(format!("unexpected token error {other}").into()),
      };
      assert!(matches!(res, Err(BotgeCoreError::Token { kind: k, .. }) if k == kind));
    }
  }

  for case in arr(&traces, "activityTokens")? {
    let status = u16::try_from(req_u64(case, "status")?)?;
    let res = parse_activity_access_token(
      status,
      req_str(case, "body")?.to_owned(),
      req_u64(case, "nowMs")?,
    );
    let expected = field(case, "expected")?;
    if opt_str(expected, "kind") == Some("ok") {
      let tok = res?;
      assert_eq!(tok.value, req_str(expected, "value")?);
      assert_eq!(tok.expires_at_ms, req_u64(expected, "expiresAtMs")?);
    } else {
      let kind = match req_str(expected, "errorKind")? {
        "oauth_expired" => ApiErrorKind::OAuthExpired,
        "malformed" => ApiErrorKind::Malformed,
        other => return Err(format!("unexpected activity error {other}").into()),
      };
      assert!(matches!(res, Err(BotgeCoreError::Api { kind: k, .. }) if k == kind));
    }
  }

  for case in arr(&traces, "callbacks")? {
    let res = validate_oauth_callback(
      req_str(case, "redirectUrl")?.to_owned(),
      req_str(case, "expectedState")?.to_owned(),
    );
    let expected = field(case, "expected")?;
    if opt_str(expected, "kind") == Some("ok") {
      assert_eq!(res?, req_str(expected, "code")?);
    } else {
      let kind = match req_str(expected, "error")? {
        "state_mismatch" => OAuthCallbackErrorKind::StateMismatch,
        "denied" => OAuthCallbackErrorKind::Denied,
        "missing_code" => OAuthCallbackErrorKind::MissingCode,
        "invalid_url" => OAuthCallbackErrorKind::InvalidUrl,
        other => return Err(format!("unexpected callback error {other}").into()),
      };
      assert!(matches!(res, Err(BotgeCoreError::OAuthCallback { kind: k, .. }) if k == kind));
    }
  }

  assert_oauth_url_and_form_helpers()
}

fn assert_oauth_url_and_form_helpers() -> TestResult {
  assert_eq!(
    validate_oauth_callback_with_redirect(
      "http://127.0.0.1:4317/callback?state=s1&code=c1".to_owned(),
      "http://127.0.0.1:4317/callback".to_owned(),
      "s1".to_owned()
    )?,
    "c1"
  );
  assert!(matches!(
    validate_oauth_callback_with_redirect(
      "http://127.0.0.1:4317/other?state=s1&code=c1".to_owned(),
      "http://127.0.0.1:4317/callback".to_owned(),
      "s1".to_owned()
    ),
    Err(BotgeCoreError::OAuthCallback { .. })
  ));

  assert_eq!(base64url_no_pad(b"hi!".to_vec()), "aGkh");
  assert!(constant_time_eq("abc".to_owned(), "abc".to_owned()));
  assert!(!constant_time_eq("abc".to_owned(), "abd".to_owned()));
  assert!(is_token_expiring(1000, 970, 30));
  assert!(!is_token_expiring(1000, 969, 30));

  let auth_url = build_authorize_url(
    "https://discord.com/oauth2/authorize".to_owned(),
    "cid".to_owned(),
    "http://127.0.0.1:4317/cb".to_owned(),
    "chal".to_owned(),
    "st".to_owned(),
  )?;
  assert!(auth_url.contains("code_challenge=chal"));
  assert!(matches!(
    build_authorize_url(
      "not-a-url".to_owned(),
      "c".to_owned(),
      "r".to_owned(),
      "k".to_owned(),
      "s".to_owned()
    ),
    Err(BotgeCoreError::OAuthCallback { .. })
  ));

  let ex: Vec<FormPair> = build_token_exchange_form(
    "c".to_owned(),
    "code".to_owned(),
    "r".to_owned(),
    "v".to_owned(),
  );
  assert_eq!(ex.len(), 5);
  assert_eq!(
    build_refresh_form("c".to_owned(), "ref".to_owned()).len(),
    3
  );
  assert_eq!(build_revoke_form("c".to_owned(), "acc".to_owned()).len(), 3);
  Ok(())
}

#[test]
fn oauth_session_handle_matches_parity_traces() -> TestResult {
  let traces = read_json("parity/oauth-traces.json")?;
  for trace in arr(&traces, "sessionTraces")? {
    let session = AuthSessionHandle::new(30);
    assert!(!session.is_signed_in());
    assert_eq!(session.epoch(), 0);
    assert_eq!(session.tokens(), None);
    for step in arr(trace, "steps")? {
      run_oauth_session_step(&session, step)?;
    }
    assert!(!session.fail_refresh(999, true));
  }

  let session = AuthSessionHandle::new(30);
  session.sign_in(OAuthTokens {
    access_token: "a".to_owned(),
    refresh_token: Some("r".to_owned()),
    expires_at: 100,
    scope: "identify".to_owned(),
  });
  let EnsureTokenOutcome::StartRefresh { epoch, .. } = session.ensure_valid_token(90) else {
    return Err("expected StartRefresh".into());
  };
  assert!(!session.fail_refresh(epoch, false));
  assert!(session.is_signed_in());
  let EnsureTokenOutcome::StartRefresh { epoch: e2, .. } = session.force_refresh() else {
    return Err("expected StartRefresh".into());
  };
  assert!(session.fail_refresh(e2, true));
  assert!(!session.is_signed_in());
  Ok(())
}

fn run_oauth_session_step(session: &AuthSessionHandle, step: &Value) -> TestResult {
  match req_str(step, "op")? {
    "signIn" => {
      session.sign_in(OAuthTokens {
        access_token: req_str(step, "accessToken")?.to_owned(),
        refresh_token: opt_str(step, "refreshToken").map(str::to_owned),
        expires_at: req_u64(step, "expiresAt")?,
        scope: "identify".to_owned(),
      });
      assert_eq!(session.is_signed_in(), req_bool(step, "expectedSignedIn")?);
      assert!(session.tokens().is_some());
    }
    "signOut" => {
      let revoked = session.sign_out();
      assert_eq!(revoked.as_deref(), opt_str(step, "expectedRevokedToken"));
      assert_eq!(session.is_signed_in(), req_bool(step, "expectedSignedIn")?);
    }
    "ensureValidToken" => {
      let outcome = session.ensure_valid_token(req_u64(step, "nowSecs")?);
      assert_ensure_outcome(&outcome, step)?;
    }
    "forceRefresh" => {
      let outcome = session.force_refresh();
      assert_ensure_outcome(&outcome, step)?;
    }
    "completeRefresh" => {
      let tokens = OAuthTokens {
        access_token: req_str(step, "accessToken")?.to_owned(),
        refresh_token: opt_str(step, "refreshToken").map(str::to_owned),
        expires_at: req_u64(step, "expiresAt")?,
        scope: "identify".to_owned(),
      };
      let applied = session
        .complete_refresh(req_u64(step, "epoch")?, tokens)
        .is_some();
      assert_eq!(applied, req_bool(step, "expectedApplied")?);
    }
    "shouldRetryOAuthExpired" => {
      assert_eq!(
        session.should_retry_oauth_expired(),
        req_bool(step, "expectedRetry")?
      );
    }
    other => return Err(format!("unexpected oauth step {other}").into()),
  }
  Ok(())
}

fn assert_ensure_outcome(outcome: &EnsureTokenOutcome, step: &Value) -> TestResult {
  match req_str(step, "expectedAction")? {
    "ready" => assert!(matches!(
      outcome,
      EnsureTokenOutcome::Ready { access_token }
        if Some(access_token.as_str()) == opt_str(step, "expectedToken")
    )),
    "start_refresh" => assert!(matches!(
      outcome,
      EnsureTokenOutcome::StartRefresh { epoch, .. }
        if Some(*epoch) == step.get("expectedEpoch").and_then(Value::as_u64)
    )),
    "await_in_flight_refresh" => assert!(matches!(
      outcome,
      EnsureTokenOutcome::AwaitInFlightRefresh { epoch, waiters }
        if Some(*epoch) == step.get("expectedEpoch").and_then(Value::as_u64)
          && Some(*waiters) == step.get("expectedWaiters").and_then(Value::as_u64)
    )),
    "needs_sign_in" => assert_eq!(*outcome, EnsureTokenOutcome::NeedsSignIn),
    other => return Err(format!("unexpected ensure action {other}").into()),
  }
  Ok(())
}

#[test]
fn discovery_and_catalog_helpers_match_fixtures() -> TestResult {
  let req_json = build_discovery_request(
    DiscoveryMode::Trending,
    1,
    EmoteFilter {
      query: "cat".to_owned(),
      tags_input: "meme, cute".to_owned(),
      motion: MotionFilter::Animated,
      overlay: OverlayFilter::Regular,
      added_only: false,
      include_synthetic_tags: true,
      max_tag_terms: Some(12),
    },
  )?;
  assert!(req_json.contains("TRENDING_WEEKLY"));

  let page = parse_seventv_page(
    read_text("discovery/seventv-page.json")?,
    CdnOrigin::RelativeProxy,
  )?;
  let expected = read_json("discovery/seventv-page.expected.json")?;
  assert_eq!(u64::from(page.page_count), req_u64(&expected, "pageCount")?);
  assert_eq!(page.emotes.len(), arr(&expected, "emotes")?.len());

  let abs = parse_seventv_page(
    read_text("discovery/seventv-page.json")?,
    CdnOrigin::AbsoluteCdn,
  )?;
  let first_abs = abs.emotes.first().ok_or("missing emote")?;
  assert!(first_abs.image.starts_with("https://cdn.7tv.app/"));
  assert!(matches!(
    parse_seventv_page("{".to_owned(), CdnOrigin::RelativeProxy),
    Err(BotgeCoreError::Malformed { .. })
  ));

  assert_eq!(
    parse_emote_tags(r#"[" a ", "", "a", "b"]"#.to_owned())?,
    vec!["a", "b"]
  );
  assert!(matches!(
    parse_emote_tags("{".to_owned()),
    Err(BotgeCoreError::Malformed { .. })
  ));

  let snap = parse_catalog_snapshot(
    r#"[{"name":"Wave","source":"Demo","image":"emotes/wave.png","animated":false,"tags":["hi"]}]"#
      .to_owned(),
    CatalogParseMode::Demo,
  )?;
  assert_eq!(snap.len(), 1);
  assert!(matches!(
    parse_catalog_snapshot("not-array".to_owned(), CatalogParseMode::Server),
    Err(BotgeCoreError::Malformed { .. })
  ));

  let server_ok = parse_server_catalog(read_text("wire/catalog-page.json")?)?;
  let ServerCatalogOutcome::Catalog { page: server_page } = server_ok else {
    return Err("expected Catalog".into());
  };
  assert_eq!(
    parse_server_catalog(r#"{"message":"Pick a server"}"#.to_owned())?,
    ServerCatalogOutcome::Message {
      message: "Pick a server".to_owned(),
    }
  );
  assert!(matches!(
    parse_server_catalog("not-json".to_owned())?,
    ServerCatalogOutcome::Message { .. }
  ));
  assert!(matches!(
    parse_server_catalog("[]".to_owned())?,
    ServerCatalogOutcome::Message { .. }
  ));
  assert!(matches!(
    parse_server_catalog(r#"{"emotes":[123]}"#.to_owned()),
    Err(BotgeCoreError::Malformed { .. })
  ));

  let resolved = resolve_discovery_against_catalog(page.emotes.clone(), server_page.emotes, true);
  assert_eq!(resolved.len(), page.emotes.len());
  let converted = discovery_emote_to_catalog(page.emotes.first().ok_or("emote")?.clone());
  assert_eq!(converted.source, "7TV");

  let filter = EmoteFilter {
    query: String::new(),
    tags_input: "7TV".to_owned(),
    motion: MotionFilter::Any,
    overlay: OverlayFilter::Any,
    added_only: false,
    include_synthetic_tags: true,
    max_tag_terms: Some(12),
  };
  assert_ne!(filter_catalog_emotes(resolved, filter.clone()).len(), 0);
  assert!(filter_matches_emote(filter, converted.clone()));
  assert!(synthetic_tags(converted).contains(&"7TV".to_owned()));
  Ok(())
}

#[test]
fn watch_and_catalog_sync_handles_match_parity_traces() -> TestResult {
  let sync_traces = read_json("parity/catalog-sync-traces.json")?;
  for trace in arr(&sync_traces, "watchTraces")? {
    let watch = WatchReducerHandle::new();
    assert_eq!(watch.status(), WatchStatus::Idle);
    assert_eq!(watch.reconnect_attempt(), 0);
    assert!(!watch.connected_before());
    for step in arr(trace, "steps")? {
      let tr = watch.step(parse_watch_step_input(step)?);
      assert_watch_phase(&tr.status, step)?;
      assert_watch_effects(&tr.effects, arr(step, "expectedEffects")?)?;
    }
    assert_eq!(
      watch.step(WatchEventInput::Stop).status,
      WatchStatus::Stopped
    );
  }

  for trace in arr(&sync_traces, "syncTraces")? {
    let sync = CatalogSyncHandle::new();
    assert_eq!(sync.guild_id(), None);
    assert_eq!(sync.loaded_epoch(), None);
    assert_eq!(sync.catalog(), None);
    assert!(!sync.needs_refresh());
    assert!(!sync.watch_connected_before());
    assert_eq!(sync.watch_reconnect_attempt(), 0);
    assert_eq!(sync.watch_status(), WatchStatus::Idle);
    assert_eq!(
      sync.step_watch(WatchEventInput::Start).status,
      WatchStatus::Connecting
    );
    for step in arr(trace, "steps")? {
      run_catalog_sync_step(&sync, step)?;
    }
    assert!(sync.request_navigation("333".to_owned()));
    let ep = sync.begin_catalog_load();
    assert!(sync.mark_catalog_loaded(ep));
  }

  assert_eq!(watch_delay_secs(0), 1);
  assert_eq!(watch_delay_ms(5), 30_000);
  assert_eq!(
    watch_ws_url("https://botge.example.com".to_owned())?,
    "wss://botge.example.com/app/v1/catalog/ws"
  );
  assert_eq!(
    socket_ws_url(
      "http://127.0.0.1:3080".to_owned(),
      "/app/v1/game/ws".to_owned()
    )?,
    "ws://127.0.0.1:3080/app/v1/game/ws"
  );
  assert!(matches!(
    watch_ws_url("ftp://bad".to_owned()),
    Err(BotgeCoreError::Validation { .. })
  ));
  assert!(matches!(
    socket_ws_url("ftp://bad".to_owned(), "/ws".to_owned()),
    Err(BotgeCoreError::Validation { .. })
  ));
  Ok(())
}

fn parse_watch_step_input(step: &Value) -> Result<WatchEventInput, Box<dyn std::error::Error>> {
  Ok(match req_str(step, "op")? {
    "start" => WatchEventInput::Start,
    "ticketIssued" => WatchEventInput::TicketIssued {
      ticket: req_str(step, "ticket")?.to_owned(),
    },
    "ticketRejectedAuth" => WatchEventInput::TicketRejectedAuth,
    "ticketTransientError" => WatchEventInput::TicketTransientError,
    "socketOpen" => WatchEventInput::SocketOpen,
    "frameWatching" => WatchEventInput::Frame {
      watch_event: WatchEvent::Watching,
    },
    "frameChanged" => WatchEventInput::Frame {
      watch_event: WatchEvent::Changed,
    },
    "frameError" => WatchEventInput::Frame {
      watch_event: WatchEvent::Error {
        message: req_str(step, "message")?.to_owned(),
      },
    },
    "malformedFrame" => WatchEventInput::MalformedFrame,
    "socketClosed" => WatchEventInput::SocketClosed,
    "retryTimerFired" => WatchEventInput::RetryTimerFired,
    other => return Err(format!("unexpected watch op {other}").into()),
  })
}

fn run_catalog_sync_step(sync: &CatalogSyncHandle, step: &Value) -> TestResult {
  match req_str(step, "op")? {
    "selectGuild" => {
      let switched = sync.select_guild(req_str(step, "guildId")?.to_owned());
      assert_eq!(switched, req_bool(step, "expectedSwitched")?);
      assert_eq!(sync.catalog_epoch(), req_u64(step, "expectedEpoch")?);
      assert_eq!(
        sync.pending_nav().as_deref(),
        opt_str(step, "expectedPendingNav")
      );
    }
    "beginCatalogLoad" => {
      assert_eq!(sync.begin_catalog_load(), req_u64(step, "expectedEpoch")?);
    }
    "applyCatalogPage" => {
      let applied = sync.apply_catalog_page(
        req_u64(step, "epoch")?,
        CatalogPage {
          message: String::new(),
          emotes: vec![],
          can_manage_emotes: true,
          can_compose_discovery: true,
        },
      );
      assert_eq!(applied, req_bool(step, "expectedApplied")?);
    }
    "toggleSelect" => {
      let changed = sync.toggle_select(req_str(step, "emoteId")?.to_owned());
      assert_eq!(changed, req_bool(step, "expectedChanged")?);
      let expected_sel = string_list(arr(step, "expectedSelected")?);
      assert_eq!(sync.selected_ids(), expected_sel);
    }
    "applyBatchResult" => {
      let results: Vec<EmoteChange> = arr(step, "results")?
        .iter()
        .map(|r| EmoteChange {
          emote_id: opt_str(r, "emoteId").unwrap_or_default().to_owned(),
          ok: r.get("ok").and_then(Value::as_bool).unwrap_or(false),
          message: opt_str(r, "message").unwrap_or_default().to_owned(),
        })
        .collect();
      let summary = sync.apply_batch_result(results);
      assert_eq!(
        summary.remaining_selected,
        string_list(arr(step, "expectedSelected")?)
      );
    }
    "editSettings" => {
      sync.edit_settings();
      assert_eq!(sync.dirty_settings(), req_bool(step, "expectedDirty")?);
    }
    "saveOrDiscardSettings" => {
      let target = sync.save_or_discard_settings(req_bool(step, "proceedPending")?);
      assert_eq!(target.as_deref(), opt_str(step, "expectedTarget"));
      assert_eq!(sync.guild_id().as_deref(), opt_str(step, "expectedGuild"));
      assert_eq!(sync.dirty_settings(), req_bool(step, "expectedDirty")?);
    }
    other => return Err(format!("unexpected sync op {other}").into()),
  }
  Ok(())
}

fn string_list(items: &[Value]) -> Vec<String> {
  items
    .iter()
    .filter_map(|v| v.as_str().map(str::to_owned))
    .collect()
}

#[test]
fn discovery_cache_and_guess_handle_match_parity_traces() -> TestResult {
  let sync_traces = read_json("parity/catalog-sync-traces.json")?;
  for trace in arr(&sync_traces, "discoveryCacheTraces")? {
    let cache = DiscoveryCacheHandle::new(120, 32);
    assert_eq!(cache.ticket(), 0);
    assert_eq!(cache.active_emotes(), Vec::<DiscoveryEmote>::new());
    assert_eq!(cache.active_page(), 0);
    assert!(!cache.has_more());
    let base_filter = EmoteFilter {
      query: String::new(),
      tags_input: String::new(),
      motion: MotionFilter::Any,
      overlay: OverlayFilter::Any,
      added_only: false,
      include_synthetic_tags: false,
      max_tag_terms: None,
    };
    for step in arr(trace, "steps")? {
      run_discovery_cache_step(&cache, &base_filter, step)?;
    }
    cache.clear();
  }

  let guess_traces = read_json("parity/guess-traces.json")?;
  for check in arr(&guess_traces, "snapshotChecks")? {
    let snap = snapshot_from_json(field(check, "snapshot")?)?;
    assert_eq!(
      game_snapshot_is_playing(snap.clone()),
      req_bool(check, "expectedIsPlaying")?
    );
    let expected_mr_val = field(check, "expectedMatchResult")?;
    let expected_mr = match req_str(expected_mr_val, "kind")? {
      "tie" => Some(MatchResult::Tie),
      "nobody_scored" => Some(MatchResult::NobodyScored),
      "won" => Some(MatchResult::Won {
        player_id: req_str(expected_mr_val, "player_id")?.to_owned(),
      }),
      other => return Err(format!("unexpected match result {other}").into()),
    };
    assert_eq!(game_snapshot_match_result(snap.clone()), expected_mr);
    let expected_rank = check
      .get("expectedRank")
      .and_then(Value::as_u64)
      .and_then(|v| u32::try_from(v).ok());
    assert_eq!(
      game_snapshot_rank_of(snap, req_str(check, "userId")?.to_owned()),
      expected_rank
    );
    let blur = game_snapshot_blur_radius(
      req_f64(check, "blurRemainingSecs")?,
      req_f64(check, "blurLengthSecs")?,
    );
    assert!((blur - req_f64(check, "expectedBlur")?).abs() < 1e-9);
  }
  assert_eq!(reconnect_delay_ms(0, 3), Some(1000));
  assert_eq!(reconnect_delay_ms(3, 3), None);

  for trace in arr(&guess_traces, "sessionTraces")? {
    let max_auto = u32::try_from(req_u64(trace, "maxAutoReconnect")?)?;
    let guess = GuessStateHandle::new(max_auto);
    assert_eq!(guess.max_auto_reconnect(), max_auto.min(3));
    assert!(!guess.retry_timer());
    assert_eq!(guess.snapshot(), None);
    assert_eq!(guess.user_id(), None);
    assert_eq!(guess.reconnect_attempt(), 0);
    for step in arr(trace, "steps")? {
      run_guess_step(&guess, step)?;
    }
  }
  Ok(())
}

fn run_discovery_cache_step(
  cache: &DiscoveryCacheHandle,
  base_filter: &EmoteFilter,
  step: &Value,
) -> TestResult {
  match req_str(step, "op")? {
    "beginRequest" => {
      assert_eq!(cache.begin_request(), req_u64(step, "expectedTicket")?);
    }
    "applyPage" => {
      let emotes = string_list(arr(step, "ids")?)
        .into_iter()
        .map(|id| DiscoveryEmote {
          id: id.clone(),
          name: id.clone(),
          image: format!("/7tv-cdn/emote/{id}/2x.webp"),
          preview: None,
          animated: false,
          overlay: false,
          tags: vec![],
        })
        .collect();
      let res = cache.apply_page(
        req_u64(step, "ticket")?,
        DiscoveryMode::Trending,
        base_filter.clone(),
        u32::try_from(req_u64(step, "page")?)?,
        DiscoveryPage {
          page_count: u32::try_from(req_u64(step, "pageCount")?)?,
          emotes,
        },
        req_u64(step, "nowSecs")?,
      );
      assert_eq!(res.is_some(), req_bool(step, "expectedApplied")?);
    }
    "tryCached" => {
      let res = cache.try_apply_cached(
        DiscoveryMode::Trending,
        base_filter.clone(),
        req_u64(step, "nowSecs")?,
      );
      assert_eq!(res.is_some(), req_bool(step, "expectedHit")?);
    }
    other => return Err(format!("unexpected cache op {other}").into()),
  }
  Ok(())
}

fn run_guess_step(guess: &GuessStateHandle, step: &Value) -> TestResult {
  match req_str(step, "op")? {
    "beginJoin" => {
      let fx = guess.begin_join(req_str(step, "room")?.to_owned());
      assert!(matches!(fx.as_slice(), [GuessEffect::Connect { .. }]));
      assert_eq!(guess.generation(), req_u64(step, "expectedGeneration")?);
      assert_eq!(guess.connected(), req_bool(step, "expectedConnected")?);
    }
    "joined" => {
      guess.joined(
        req_str(step, "room")?.to_owned(),
        opt_str(step, "userId").map(str::to_owned),
      );
      assert_eq!(guess.connected(), req_bool(step, "expectedConnected")?);
    }
    "joinFailed" => {
      assert_eq!(
        guess.join_failed(req_str(step, "message")?.to_owned()),
        None
      );
      assert_eq!(guess.notice().as_deref(), opt_str(step, "expectedNotice"));
    }
    "onMessage" => assert_guess_on_message(guess, step)?,
    "setDraft" => {
      guess.set_draft(req_str(step, "text")?.to_owned());
      assert_eq!(guess.draft(), req_str(step, "expectedDraft")?);
    }
    "prepareSubmit" => {
      assert_eq!(
        guess.prepare_submit().as_deref(),
        opt_str(step, "expectedSubmitted")
      );
      assert_eq!(guess.draft(), req_str(step, "expectedDraft")?);
      assert_eq!(guess.was_wrong(), req_bool(step, "expectedWasWrong")?);
    }
    "onDisconnect" => {
      let delay = guess.on_disconnect(
        req_u64(step, "generation")?,
        req_str(step, "reason")?.to_owned(),
      );
      assert_eq!(
        delay,
        step.get("expectedRetryDelayMs").and_then(Value::as_u64)
      );
      assert_eq!(guess.generation(), req_u64(step, "expectedGeneration")?);
      if step.get("expectedNotice").is_some() {
        assert_eq!(guess.notice().as_deref(), opt_str(step, "expectedNotice"));
      }
    }
    "leave" => {
      assert_eq!(guess.leave(), vec![GuessEffect::CloseSocket]);
      assert_eq!(guess.room(), None);
    }
    _ => return Err("unexpected guess op".into()),
  }
  Ok(())
}

fn assert_guess_on_message(guess: &GuessStateHandle, step: &Value) -> TestResult {
  let fx = guess.on_message(
    req_u64(step, "generation")?,
    game_message_from_json(field(step, "message")?)?,
  );
  assert_eq!(fx, Vec::<GuessEffect>::new());
  if let Some(w) = step.get("expectedWasWrong").and_then(Value::as_bool) {
    assert_eq!(guess.was_wrong(), w);
  }
  if let Some(p) = step.get("expectedIsPlaying").and_then(Value::as_bool) {
    assert_eq!(guess.is_playing(), p);
  }
  if let Some(conf) = step
    .get("expectedNeedsLeaveConfirmation")
    .and_then(Value::as_bool)
  {
    assert_eq!(guess.needs_leave_confirmation(), conf);
  }
  if step.get("expectedNotice").is_some() {
    assert_eq!(guess.notice().as_deref(), opt_str(step, "expectedNotice"));
  }
  Ok(())
}

fn assert_watch_phase(status: &WatchStatus, step: &Value) -> TestResult {
  match req_str(step, "expectedPhase")? {
    "idle" => assert_eq!(*status, WatchStatus::Idle),
    "connecting" => assert_eq!(*status, WatchStatus::Connecting),
    "live" => assert_eq!(*status, WatchStatus::Live),
    "stopped" => assert_eq!(*status, WatchStatus::Stopped),
    "disconnected" => assert!(matches!(
      status,
      WatchStatus::Disconnected { delay_ms, .. }
        if Some(*delay_ms) == step.get("expectedDelayMs").and_then(Value::as_u64)
    )),
    other => return Err(format!("unexpected watch phase {other}").into()),
  }
  Ok(())
}

fn assert_watch_effects(effects: &[WatchEffect], expected: &[Value]) -> TestResult {
  assert_eq!(effects.len(), expected.len());
  for (actual, exp) in effects.iter().zip(expected.iter()) {
    if let Some(name) = exp.as_str() {
      match name {
        "fetch_ticket" => assert_eq!(*actual, WatchEffect::FetchTicket),
        "open_socket" => assert_eq!(*actual, WatchEffect::OpenSocket),
        "refresh_catalog" => assert_eq!(*actual, WatchEffect::RefreshCatalog),
        "close_socket" => assert_eq!(*actual, WatchEffect::CloseSocket),
        other => return Err(format!("unexpected watch effect {other}").into()),
      }
    } else if let Some(ticket) = opt_str(exp, "send_watch") {
      assert_eq!(
        *actual,
        WatchEffect::SendWatch {
          ticket: ticket.to_owned()
        }
      );
    } else if let Some(delay) = exp.get("schedule_retry").and_then(Value::as_u64) {
      assert_eq!(*actual, WatchEffect::ScheduleRetry { delay_ms: delay });
    }
  }
  Ok(())
}

fn snapshot_from_json(value: &Value) -> Result<GameSnapshot, Box<dyn std::error::Error>> {
  let msg = json!({ "type": "state", "state": value });
  let GameMessage::State { state } = parse_game_message(msg.to_string())? else {
    return Err("expected state message".into());
  };
  Ok(state)
}

fn game_message_from_json(value: &Value) -> Result<GameMessage, Box<dyn std::error::Error>> {
  Ok(parse_game_message(value.to_string())?)
}
