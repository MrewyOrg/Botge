//! Golden fixture tests for `#372` wire/discovery/game JSONs and `#402` cross-client parity suites.

use std::path::PathBuf;

use serde::{Deserialize, de::DeserializeOwned};

use crate::{
  catalog_sync::{CatalogSyncState, WatchEffect, WatchEventInput, WatchReducer, WatchStatus},
  discovery::{
    CdnOrigin, DiscoveryCache, DiscoveryCacheKey, DiscoveryEmote, DiscoveryMode, DiscoveryPage,
    EmoteFilter, parse_seventv_page,
  },
  guess::{GuessState, MatchResult, format_hint_slots, limited_guess},
  oauth::{
    AuthSessionReducer, EnsureTokenOutcome, OAuthCallbackError, OAuthTokens, RefreshCompletion,
    TokenError, parse_activity_access_token, parse_discord_token_response, validate_oauth_callback,
  },
  validation::{
    CdnUrlPolicy, GameRoomCode, NormalizedUrl, ServerUrlPolicy, border_css_hex, is_compose_token,
    is_valid_bearer_token, is_valid_game_image_token, is_valid_seventv_id, normalize_api_base_url,
    normalize_border_hex, parse_seventv_emote_url, resolve_cdn_image_url, validate_snowflake,
  },
  wire::{
    AccessToken, AddEmoteResponse, BorderResponse, CatalogEdit, CatalogHistoryResponse,
    CatalogPage, CatalogPreview, EmoteChange, EmoteSettingsResponse, GameMessage, GamePhase,
    GameSnapshot, GameTicket, GuildsResponse, RemoveEmoteResponse, RestoredCatalogResponse,
    VoiceSettingsResponse, WatchEvent, WatchTicket,
  },
};

type TestResult = Result<(), Box<dyn std::error::Error>>;

fn fixture_root() -> PathBuf {
  PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures")
}

fn read_json<T: DeserializeOwned>(rel: &str) -> Result<T, Box<dyn std::error::Error>> {
  let path = fixture_root().join(rel);
  let raw = std::fs::read_to_string(&path)?;
  Ok(serde_json::from_str(&raw)?)
}

fn read_text(rel: &str) -> Result<String, Box<dyn std::error::Error>> {
  let path = fixture_root().join(rel);
  Ok(std::fs::read_to_string(&path)?)
}

#[derive(Deserialize)]
struct GuessLimitFixture {
  cases: Vec<GuessLimitCase>,
}

#[derive(Deserialize)]
struct GuessLimitCase {
  phase: GamePhase,
  hint: String,
  text: String,
  expected: String,
}

#[test]
fn decodes_all_372_non_game_wire_fixtures() -> TestResult {
  let access: AccessToken = read_json("wire/access-token.json")?;
  assert_eq!(access.access_token, "golden-access-token");
  assert_eq!(access.expires_in, 3_600);

  let guilds: GuildsResponse = read_json("wire/guilds.json")?;
  assert_eq!(guilds.guilds.len(), 2);
  assert!(guilds.guilds.first().is_some_and(|g| g.administrator));

  let catalog: CatalogPage = read_json("wire/catalog-page.json")?;
  assert!(catalog.can_manage_emotes);
  assert!(!catalog.can_compose_discovery);
  assert_eq!(catalog.emotes.len(), 2);

  let changes: Vec<EmoteChange> = read_json("wire/emote-changes.json")?;
  assert_eq!(changes.len(), 2);
  assert!(changes.first().is_some_and(|c| c.ok));
  assert!(changes.get(1).is_some_and(|c| !c.ok));

  let voice: VoiceSettingsResponse = read_json("wire/voice-settings.json")?;
  assert_eq!(voice.channels.len(), 2);
  assert_eq!(voice.voice.status_emoji.as_deref(), Some("🌴"));

  let emote_settings: EmoteSettingsResponse = read_json("wire/emote-settings.json")?;
  assert!(!emote_settings.allow_everyone);
  assert_eq!(emote_settings.roles.len(), 2);

  let border: BorderResponse = read_json("wire/border-color.json")?;
  assert_eq!(border.color, "FF7700");
  let cleared: BorderResponse = read_json("wire/border-cleared.json")?;
  assert_eq!(cleared.color, "");

  let history: CatalogHistoryResponse = read_json("wire/catalog-history.json")?;
  assert_eq!(history.current_revision, 4);
  assert_eq!(history.revisions.len(), 5);
  assert_eq!(
    history.revisions.first().map(|r| &r.edit),
    Some(&CatalogEdit::Restored { revision: 1 })
  );
  assert_eq!(
    history.revisions.get(4).map(|r| &r.edit),
    Some(&CatalogEdit::Baseline)
  );

  let preview: CatalogPreview = read_json("wire/catalog-preview.json")?;
  assert_eq!(preview.target_revision, 1);
  assert!(preview.order_changed);

  let restored: RestoredCatalogResponse = read_json("wire/catalog-restored.json")?;
  assert_eq!(restored.current_revision, 5);

  let minimal_catalog: CatalogPage =
    serde_json::from_str(r#"{"emotes":[],"canManageEmotes":false,"canComposeDiscovery":false}"#)?;
  assert_eq!(minimal_catalog.message, "");
  assert_eq!(minimal_catalog.emotes.len(), 0);

  let minimal_add: AddEmoteResponse = serde_json::from_str(r#"{"message":"Added."}"#)?;
  assert_eq!(minimal_add.message, "Added.");
  assert!(!minimal_add.added);

  let minimal_remove: RemoveEmoteResponse = serde_json::from_str(r#"{"message":"Removed."}"#)?;
  assert_eq!(minimal_remove.message, "Removed.");
  assert!(!minimal_remove.removed);

  let compat_history: CatalogHistoryResponse = serde_json::from_str(
    r#"{"currentRevision":3,"revisions":[
      {"revision":3,"recordedAt":3,"actorId":null,"edit":{"type":"future"}},
      {"revision":2,"recordedAt":2,"actorId":"7","edit":{"type":"removed","name":"Clap"}},
      {"revision":1,"recordedAt":1,"actorId":"7","edit":{"type":"added","name":"Wave"}}
    ]}"#,
  )?;
  assert_eq!(compat_history.revisions.len(), 3);
  assert_eq!(
    compat_history.revisions.first().map(|r| &r.edit),
    Some(&CatalogEdit::Unknown)
  );
  assert_eq!(
    compat_history.revisions.get(1).map(|r| &r.edit),
    Some(&CatalogEdit::Removed {
      emote_id: String::new(),
      name: "Clap".to_owned(),
    })
  );
  assert_eq!(
    compat_history.revisions.get(2).map(|r| &r.edit),
    Some(&CatalogEdit::Added {
      emote_id: String::new(),
      name: "Wave".to_owned(),
    })
  );
  Ok(())
}

#[test]
fn decodes_372_watch_game_discovery_and_guess_limit_fixtures() -> TestResult {
  let watch_ticket: WatchTicket = read_json("wire/watch-ticket.json")?;
  assert_eq!(watch_ticket.ticket, "golden-watch-ticket");
  assert_eq!(
    read_json::<WatchEvent>("wire/watch-watching.json")?,
    WatchEvent::Watching
  );
  assert_eq!(
    read_json::<WatchEvent>("wire/watch-changed.json")?,
    WatchEvent::Changed
  );
  assert_eq!(
    read_json::<WatchEvent>("wire/watch-error.json")?,
    WatchEvent::Error {
      message: "Could not watch the catalog.".to_owned()
    }
  );

  let game_ticket: GameTicket = read_json("wire/game-ticket.json")?;
  assert_eq!(game_ticket.ticket, "golden-game-ticket");
  assert_eq!(game_ticket.user_id, "42");
  assert!(matches!(
    read_json::<GameMessage>("wire/game-lobby.json")?,
    GameMessage::State { state } if state.phase == GamePhase::Lobby && state.notice.is_some()
  ));
  assert!(matches!(
    read_json::<GameMessage>("wire/game-round.json")?,
    GameMessage::State { state } if state.phase == GamePhase::Round && state.hint.as_deref() == Some("K__W")
  ));
  assert!(matches!(
    read_json::<GameMessage>("wire/game-reveal.json")?,
    GameMessage::State { state } if state.phase == GamePhase::Reveal && state.winner.as_deref() == Some("42")
  ));
  assert_eq!(
    read_json::<GameMessage>("wire/game-wrong.json")?,
    GameMessage::Wrong
  );
  assert!(matches!(
    read_json::<GameMessage>("wire/game-error.json")?,
    GameMessage::Error { .. }
  ));

  let discovery_raw = read_text("discovery/seventv-page.json")?;
  let expected_discovery: DiscoveryPage = read_json("discovery/seventv-page.expected.json")?;
  let actual_discovery =
    parse_seventv_page(&discovery_raw, CdnOrigin::RelativeProxy).map_err(std::io::Error::other)?;
  assert_eq!(actual_discovery, expected_discovery);

  let guess_limit: GuessLimitFixture = read_json("game/guess-limit.json")?;
  for case in guess_limit.cases {
    assert_eq!(
      limited_guess(Some(case.phase), Some(&case.hint), &case.text),
      case.expected
    );
  }
  Ok(())
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct ValidationVectors {
  seven_tv_ids: Vec<IdCase>,
  seven_tv_urls: Vec<UrlCase>,
  snowflakes: Vec<SnowflakeCase>,
  server_urls: ServerUrls,
  border_hexes: Vec<BorderCase>,
  bearer_tokens: Vec<TokenCase>,
  compose_tokens: Vec<ComposeCase>,
  game_image_tokens: Vec<GameTokenCase>,
  cdn_urls: CdnUrls,
  room_codes: RoomCodes,
  guess_limits: Vec<GuessCase>,
}

#[derive(Deserialize)]
struct IdCase {
  id: String,
  valid: bool,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct UrlCase {
  url: String,
  expected_id: Option<String>,
}

#[derive(Deserialize)]
struct SnowflakeCase {
  raw: String,
  valid: bool,
  trimmed: Option<String>,
}

#[derive(Deserialize)]
struct ServerUrls {
  strict: Vec<StrictUrlCase>,
  extension: Vec<ExtUrlCase>,
}

#[derive(Deserialize)]
struct StrictUrlCase {
  raw: String,
  expected: Option<String>,
}

#[derive(Deserialize)]
struct ExtUrlCase {
  raw: String,
  expected: Option<NormalizedUrl>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct BorderCase {
  raw: String,
  expected: Option<String>,
  css_hex: Option<String>,
}

#[derive(Deserialize)]
struct TokenCase {
  raw: String,
  valid: bool,
}

#[derive(Deserialize)]
struct ComposeCase {
  token: String,
  valid: bool,
}

#[derive(Deserialize)]
struct GameTokenCase {
  token: String,
  valid: bool,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct CdnUrls {
  preserve_extension: Vec<CdnCase>,
  force_gif_or_png: Vec<CdnCase>,
}

#[derive(Deserialize)]
struct CdnCase {
  path: String,
  animated: bool,
  expected: Option<String>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct RoomCodes {
  parse: Vec<RoomParseCase>,
  from_bytes: Vec<RoomBytesCase>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct RoomParseCase {
  raw: String,
  code: Option<String>,
  instance_id: Option<String>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct RoomBytesCase {
  bytes: [u8; 6],
  code: String,
  instance_id: String,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct GuessCase {
  phase: GamePhase,
  hint: Option<String>,
  typed: String,
  expected: String,
  formatted_hint: String,
}

#[test]
fn parity_validation_vectors_match() -> TestResult {
  let v: ValidationVectors = read_json("parity/validation-vectors.json")?;
  for c in &v.seven_tv_ids {
    assert_eq!(is_valid_seventv_id(&c.id), c.valid, "7TV ID {}", c.id);
  }
  for c in &v.seven_tv_urls {
    assert_eq!(
      parse_seventv_emote_url(&c.url),
      c.expected_id,
      "7TV URL {}",
      c.url
    );
  }
  for c in &v.snowflakes {
    let res = validate_snowflake(&c.raw, "id");
    assert_eq!(res.is_ok(), c.valid, "snowflake {}", c.raw);
    assert_eq!(res.ok(), c.trimmed);
  }
  for c in &v.server_urls.strict {
    let res = normalize_api_base_url(&c.raw, ServerUrlPolicy::Strict).map(|u| u.base_url);
    assert_eq!(res.ok(), c.expected, "strict URL {}", c.raw);
  }
  for c in &v.server_urls.extension {
    let res = normalize_api_base_url(&c.raw, ServerUrlPolicy::ExtensionUserInput);
    assert_eq!(res.ok(), c.expected, "extension URL {}", c.raw);
  }
  assert_validation_tokens_and_cdn(&v);
  Ok(())
}

fn assert_validation_tokens_and_cdn(v: &ValidationVectors) {
  for c in &v.border_hexes {
    let res = normalize_border_hex(&c.raw);
    assert_eq!(res.as_ref().ok().cloned(), c.expected, "border {}", c.raw);
    if let Ok(hex) = res {
      assert_eq!(border_css_hex(&hex), c.css_hex);
    }
  }
  for c in &v.bearer_tokens {
    assert_eq!(is_valid_bearer_token(&c.raw), c.valid);
  }
  for c in &v.compose_tokens {
    assert_eq!(is_compose_token(&c.token), c.valid);
  }
  for c in &v.game_image_tokens {
    assert_eq!(is_valid_game_image_token(&c.token), c.valid);
  }
  for c in &v.cdn_urls.preserve_extension {
    assert_eq!(
      resolve_cdn_image_url(&c.path, CdnUrlPolicy::PreserveExtension, c.animated),
      c.expected
    );
  }
  for c in &v.cdn_urls.force_gif_or_png {
    assert_eq!(
      resolve_cdn_image_url(&c.path, CdnUrlPolicy::ForceGifOrPng, c.animated),
      c.expected
    );
  }
  for c in &v.room_codes.parse {
    let parsed = GameRoomCode::parse(&c.raw);
    assert_eq!(parsed.as_ref().map(|r| r.code().to_owned()), c.code);
    assert_eq!(parsed.map(|r| r.instance_id()), c.instance_id);
  }
  for c in &v.room_codes.from_bytes {
    let room = GameRoomCode::from_random_bytes(c.bytes);
    assert_eq!(room.code(), c.code);
    assert_eq!(room.instance_id(), c.instance_id);
  }
  for c in &v.guess_limits {
    assert_eq!(
      limited_guess(Some(c.phase), c.hint.as_deref(), &c.typed),
      c.expected
    );
    assert_eq!(format_hint_slots(c.hint.as_deref()), c.formatted_hint);
  }
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct OAuthParity {
  token_responses: Vec<TokenRespCase>,
  activity_tokens: Vec<ActivityTokenCase>,
  callbacks: Vec<CallbackCase>,
  session_traces: Vec<SessionTrace>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct TokenRespCase {
  status: u16,
  body: String,
  now_secs: u64,
  expected: serde_json::Value,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct ActivityTokenCase {
  status: u16,
  body: String,
  now_ms: u64,
  expected: serde_json::Value,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct CallbackCase {
  redirect_url: String,
  expected_state: String,
  expected: serde_json::Value,
}

#[derive(Deserialize)]
struct SessionTrace {
  name: String,
  steps: Vec<serde_json::Value>,
}

fn json_str<'a>(
  val: &'a serde_json::Value,
  key: &str,
) -> Result<&'a str, Box<dyn std::error::Error>> {
  val
    .get(key)
    .and_then(serde_json::Value::as_str)
    .ok_or_else(|| format!("missing string key {key}").into())
}

fn json_u64(val: &serde_json::Value, key: &str) -> Result<u64, Box<dyn std::error::Error>> {
  val
    .get(key)
    .and_then(serde_json::Value::as_u64)
    .ok_or_else(|| format!("missing u64 key {key}").into())
}

fn json_bool(val: &serde_json::Value, key: &str) -> Result<bool, Box<dyn std::error::Error>> {
  val
    .get(key)
    .and_then(serde_json::Value::as_bool)
    .ok_or_else(|| format!("missing bool key {key}").into())
}

#[test]
fn parity_oauth_traces_match() -> TestResult {
  let suite: OAuthParity = read_json("parity/oauth-traces.json")?;
  assert_oauth_parsers(&suite)?;
  for trace in &suite.session_traces {
    run_oauth_session_trace(trace)?;
  }
  Ok(())
}

fn assert_oauth_parsers(suite: &OAuthParity) -> TestResult {
  for c in &suite.token_responses {
    let actual = parse_discord_token_response(c.status, &c.body, c.now_secs);
    match json_str(&c.expected, "kind")? {
      "ok" => {
        let tok = actual?;
        assert_eq!(tok.access_token, json_str(&c.expected, "accessToken")?);
        assert_eq!(
          tok.refresh_token.as_deref(),
          c.expected
            .get("refreshToken")
            .and_then(serde_json::Value::as_str)
        );
        assert_eq!(tok.expires_at, json_u64(&c.expected, "expiresAt")?);
        assert_eq!(tok.scope, json_str(&c.expected, "scope")?);
      }
      "err" => {
        let err = actual.err().ok_or("expected token error")?;
        let kind = match err {
          TokenError::Rejected(_) => "rejected",
          TokenError::RateLimited(_) => "rate_limited",
          TokenError::Unavailable(_) => "unavailable",
          TokenError::Malformed(_) => "malformed",
        };
        assert_eq!(kind, json_str(&c.expected, "error")?);
      }
      other => return Err(format!("unexpected kind: {other}").into()),
    }
  }
  for c in &suite.activity_tokens {
    let actual = parse_activity_access_token(c.status, &c.body, c.now_ms);
    match json_str(&c.expected, "kind")? {
      "ok" => {
        let tok = actual?;
        assert_eq!(tok.value, json_str(&c.expected, "value")?);
        assert_eq!(tok.expires_at_ms, json_u64(&c.expected, "expiresAtMs")?);
      }
      "err" => {
        let err = actual.err().ok_or("expected api error")?;
        assert_eq!(
          serde_json::to_value(err.kind)?,
          *c.expected.get("errorKind").ok_or("missing errorKind")?
        );
      }
      other => return Err(format!("unexpected kind: {other}").into()),
    }
  }
  for c in &suite.callbacks {
    let actual = validate_oauth_callback(&c.redirect_url, &c.expected_state);
    match json_str(&c.expected, "kind")? {
      "ok" => assert_eq!(actual?, json_str(&c.expected, "code")?),
      "err" => {
        let err = actual.err().ok_or("expected callback error")?;
        let kind = match err {
          OAuthCallbackError::InvalidUrl(_) => "invalid_url",
          OAuthCallbackError::Denied(_) => "denied",
          OAuthCallbackError::StateMismatch => "state_mismatch",
          OAuthCallbackError::MissingCode => "missing_code",
        };
        assert_eq!(kind, json_str(&c.expected, "error")?);
      }
      other => return Err(format!("unexpected kind: {other}").into()),
    }
  }
  Ok(())
}

fn run_oauth_session_trace(trace: &SessionTrace) -> TestResult {
  let mut session = AuthSessionReducer::default();
  for step in &trace.steps {
    match json_str(step, "op")? {
      "signIn" => {
        session.sign_in(OAuthTokens {
          access_token: json_str(step, "accessToken")?.to_owned(),
          refresh_token: step
            .get("refreshToken")
            .and_then(serde_json::Value::as_str)
            .map(str::to_owned),
          expires_at: json_u64(step, "expiresAt")?,
          scope: "identify".to_owned(),
        });
        assert_eq!(session.is_signed_in(), json_bool(step, "expectedSignedIn")?);
      }
      "ensureValidToken" => {
        let outcome = session.ensure_valid_token(json_u64(step, "nowSecs")?);
        assert_ensure_outcome(&trace.name, &outcome, step)?;
      }
      "forceRefresh" => {
        let outcome = session.force_refresh();
        assert_ensure_outcome(&trace.name, &outcome, step)?;
      }
      "completeRefresh" => {
        let res = session.complete_refresh(
          json_u64(step, "epoch")?,
          OAuthTokens {
            access_token: json_str(step, "accessToken")?.to_owned(),
            refresh_token: step
              .get("refreshToken")
              .and_then(serde_json::Value::as_str)
              .map(str::to_owned),
            expires_at: json_u64(step, "expiresAt")?,
            scope: "identify".to_owned(),
          },
        );
        let applied = matches!(res, RefreshCompletion::Applied(_));
        assert_eq!(
          applied,
          json_bool(step, "expectedApplied")?,
          "{}",
          trace.name
        );
      }
      "signOut" => {
        let revoked = session.sign_out();
        assert_eq!(
          revoked.as_deref(),
          step
            .get("expectedRevokedToken")
            .and_then(serde_json::Value::as_str)
        );
        assert_eq!(session.is_signed_in(), json_bool(step, "expectedSignedIn")?);
      }
      "shouldRetryOAuthExpired" => {
        assert_eq!(
          session.should_retry_oauth_expired(),
          json_bool(step, "expectedRetry")?,
          "{}",
          trace.name
        );
      }
      other => return Err(format!("unknown oauth op: {other}").into()),
    }
  }
  Ok(())
}

fn assert_ensure_outcome(
  name: &str,
  outcome: &EnsureTokenOutcome,
  step: &serde_json::Value,
) -> TestResult {
  match (outcome, json_str(step, "expectedAction")?) {
    (EnsureTokenOutcome::Ready { access_token }, "ready") => {
      assert_eq!(access_token, json_str(step, "expectedToken")?, "{name}");
    }
    (EnsureTokenOutcome::StartRefresh { epoch, .. }, "start_refresh") => {
      assert_eq!(*epoch, json_u64(step, "expectedEpoch")?, "{name}");
    }
    (EnsureTokenOutcome::AwaitInFlightRefresh { epoch, waiters }, "await_in_flight_refresh") => {
      assert_eq!(*epoch, json_u64(step, "expectedEpoch")?, "{name}");
      assert_eq!(
        *waiters,
        usize::try_from(json_u64(step, "expectedWaiters")?)?,
        "{name}"
      );
    }
    (EnsureTokenOutcome::NeedsSignIn, "needs_sign_in") => {}
    _ => return Err(format!("{name}: unexpected outcome {outcome:?} for {step}").into()),
  }
  Ok(())
}

#[derive(Deserialize)]
struct CatalogParity {
  #[serde(rename = "watchTraces")]
  watch: Vec<NamedSteps>,
  #[serde(rename = "syncTraces")]
  sync: Vec<NamedSteps>,
  #[serde(rename = "discoveryCacheTraces")]
  discovery_cache: Vec<NamedSteps>,
}

#[derive(Deserialize)]
struct NamedSteps {
  name: String,
  steps: Vec<serde_json::Value>,
}

#[test]
fn parity_catalog_sync_traces_match() -> TestResult {
  let suite: CatalogParity = read_json("parity/catalog-sync-traces.json")?;
  for trace in &suite.watch {
    run_watch_trace(trace)?;
  }
  for trace in &suite.sync {
    run_sync_trace(trace)?;
  }
  for trace in &suite.discovery_cache {
    run_cache_trace(trace)?;
  }
  Ok(())
}

fn run_watch_trace(trace: &NamedSteps) -> TestResult {
  let mut watch = WatchReducer::new();
  for step in &trace.steps {
    let input = match json_str(step, "op")? {
      "start" => WatchEventInput::Start,
      "ticketIssued" => WatchEventInput::TicketIssued {
        ticket: json_str(step, "ticket")?.to_owned(),
      },
      "ticketRejectedAuth" => WatchEventInput::TicketRejectedAuth,
      "ticketTransientError" => WatchEventInput::TicketTransientError,
      "socketOpen" => WatchEventInput::SocketOpen,
      "frameWatching" => WatchEventInput::Frame(WatchEvent::Watching),
      "frameChanged" => WatchEventInput::Frame(WatchEvent::Changed),
      "frameError" => WatchEventInput::Frame(WatchEvent::Error {
        message: json_str(step, "message")?.to_owned(),
      }),
      "malformedFrame" => WatchEventInput::MalformedFrame,
      "socketClosed" => WatchEventInput::SocketClosed,
      "retryTimerFired" => WatchEventInput::RetryTimerFired,
      other => return Err(format!("unknown watch op: {other}").into()),
    };
    let tr = watch.step(input);
    let phase = match tr.status {
      WatchStatus::Idle => "idle",
      WatchStatus::Connecting => "connecting",
      WatchStatus::Live => "live",
      WatchStatus::Disconnected { .. } => "disconnected",
      WatchStatus::Stopped => "stopped",
    };
    assert_eq!(phase, json_str(step, "expectedPhase")?, "{}", trace.name);
    if let WatchStatus::Disconnected { delay_ms, .. } = tr.status
      && let Some(expected_delay) = step
        .get("expectedDelayMs")
        .and_then(serde_json::Value::as_u64)
    {
      assert_eq!(delay_ms, expected_delay, "{}", trace.name);
    }
    let actual_effects: Vec<serde_json::Value> = tr
      .effects
      .iter()
      .map(|eff| match eff {
        WatchEffect::FetchTicket => serde_json::json!("fetch_ticket"),
        WatchEffect::OpenSocket => serde_json::json!("open_socket"),
        WatchEffect::SendWatch { ticket } => serde_json::json!({ "send_watch": ticket }),
        WatchEffect::CloseSocket => serde_json::json!("close_socket"),
        WatchEffect::RefreshCatalog => serde_json::json!("refresh_catalog"),
        WatchEffect::ScheduleRetry { delay_ms } => {
          serde_json::json!({ "schedule_retry": delay_ms })
        }
      })
      .collect();
    assert_eq!(
      serde_json::Value::Array(actual_effects),
      *step
        .get("expectedEffects")
        .ok_or("missing expectedEffects")?,
      "{}",
      trace.name
    );
  }
  Ok(())
}

fn run_sync_trace(trace: &NamedSteps) -> TestResult {
  let mut sync = CatalogSyncState::new();
  for step in &trace.steps {
    match json_str(step, "op")? {
      "selectGuild" => {
        let switched = sync.select_guild(json_str(step, "guildId")?);
        assert_eq!(
          switched,
          json_bool(step, "expectedSwitched")?,
          "{}",
          trace.name
        );
        assert_eq!(
          sync.catalog_epoch(),
          json_u64(step, "expectedEpoch")?,
          "{}",
          trace.name
        );
        if let Some(pending) = step
          .get("expectedPendingNav")
          .and_then(serde_json::Value::as_str)
        {
          assert_eq!(sync.pending_nav(), Some(pending));
        }
      }
      "beginCatalogLoad" => {
        assert_eq!(sync.begin_catalog_load(), json_u64(step, "expectedEpoch")?);
      }
      "applyCatalogPage" => {
        let applied = sync.apply_catalog_page(
          json_u64(step, "epoch")?,
          CatalogPage {
            message: "ok".to_owned(),
            emotes: vec![],
            can_manage_emotes: true,
            can_compose_discovery: false,
          },
        );
        assert_eq!(applied, json_bool(step, "expectedApplied")?);
      }
      "toggleSelect" => {
        let changed = sync.toggle_select(json_str(step, "emoteId")?);
        assert_eq!(changed, json_bool(step, "expectedChanged")?);
        assert_eq!(
          serde_json::json!(sync.selected_ids()),
          *step
            .get("expectedSelected")
            .ok_or("missing expectedSelected")?
        );
      }
      "applyBatchResult" => {
        let results: Vec<EmoteChange> =
          serde_json::from_value(step.get("results").ok_or("missing results")?.clone())?;
        let summary = sync.apply_batch_result(&results);
        assert_eq!(
          serde_json::json!(summary.remaining_selected),
          *step
            .get("expectedSelected")
            .ok_or("missing expectedSelected")?
        );
      }
      "editSettings" => {
        sync.edit_settings();
        assert_eq!(sync.dirty_settings(), json_bool(step, "expectedDirty")?);
      }
      "saveOrDiscardSettings" => {
        let proceed = json_bool(step, "proceedPending")?;
        let target = sync.save_or_discard_settings(proceed);
        assert_eq!(
          target.as_deref(),
          step
            .get("expectedTarget")
            .and_then(serde_json::Value::as_str)
        );
        assert_eq!(
          sync.guild_id(),
          step
            .get("expectedGuild")
            .and_then(serde_json::Value::as_str)
        );
        assert_eq!(sync.dirty_settings(), json_bool(step, "expectedDirty")?);
      }
      other => return Err(format!("unknown sync op: {other}").into()),
    }
  }
  Ok(())
}

fn run_cache_trace(trace: &NamedSteps) -> TestResult {
  let mut cache = DiscoveryCache::default();
  for step in &trace.steps {
    match json_str(step, "op")? {
      "beginRequest" => {
        assert_eq!(cache.begin_request(), json_u64(step, "expectedTicket")?);
      }
      "applyPage" => {
        let ticket = json_u64(step, "ticket")?;
        let mode: DiscoveryMode =
          serde_json::from_value(step.get("mode").ok_or("missing mode")?.clone())?;
        let filter = EmoteFilter {
          query: json_str(step, "query")?.to_owned(),
          ..EmoteFilter::default()
        };
        let key = DiscoveryCacheKey::from_filter(mode, &filter);
        let page_num = u32::try_from(json_u64(step, "page")?)?;
        let page_count = u32::try_from(json_u64(step, "pageCount")?)?;
        let emotes = step
          .get("ids")
          .and_then(serde_json::Value::as_array)
          .ok_or("missing ids")?
          .iter()
          .map(|id| -> Result<DiscoveryEmote, Box<dyn std::error::Error>> {
            Ok(DiscoveryEmote {
              id: id.as_str().ok_or("id str")?.to_owned(),
              name: "Emote".to_owned(),
              image: "/7tv-cdn/emote/1/2x.webp".to_owned(),
              preview: None,
              animated: false,
              overlay: false,
              tags: vec![],
            })
          })
          .collect::<Result<Vec<_>, _>>()?;
        let now_secs = json_u64(step, "nowSecs")?;
        let applied = cache.apply_page(
          ticket,
          key,
          page_num,
          &DiscoveryPage { page_count, emotes },
          now_secs,
        );
        assert_eq!(
          applied.is_some(),
          json_bool(step, "expectedApplied")?,
          "{}",
          trace.name
        );
        if let Some(list) = applied {
          let ids: Vec<&str> = list.iter().map(|e| e.id.as_str()).collect();
          assert_eq!(
            serde_json::json!(ids),
            *step.get("expectedIds").ok_or("missing expectedIds")?
          );
        }
      }
      "tryCached" => {
        let mode: DiscoveryMode =
          serde_json::from_value(step.get("mode").ok_or("missing mode")?.clone())?;
        let filter = EmoteFilter {
          query: json_str(step, "query")?.to_owned(),
          ..EmoteFilter::default()
        };
        let key = DiscoveryCacheKey::from_filter(mode, &filter);
        let now_secs = json_u64(step, "nowSecs")?;
        let hit = cache.try_apply_cached(&key, now_secs);
        assert_eq!(
          hit.is_some(),
          json_bool(step, "expectedHit")?,
          "{}",
          trace.name
        );
        if let Some(list) = hit {
          let ids: Vec<&str> = list.iter().map(|e| e.id.as_str()).collect();
          assert_eq!(
            serde_json::json!(ids),
            *step.get("expectedIds").ok_or("missing expectedIds")?
          );
        }
      }
      other => return Err(format!("unknown cache op: {other}").into()),
    }
  }
  Ok(())
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct GuessParity {
  snapshot_checks: Vec<SnapshotCheck>,
  session_traces: Vec<GuessSessionTrace>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct SnapshotCheck {
  snapshot: GameSnapshot,
  user_id: String,
  expected_is_playing: bool,
  expected_match_result: Option<MatchResult>,
  expected_rank: Option<usize>,
  blur_remaining_secs: f64,
  blur_length_secs: f64,
  expected_blur: f64,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct GuessSessionTrace {
  name: String,
  max_auto_reconnect: usize,
  steps: Vec<serde_json::Value>,
}

#[test]
fn parity_guess_traces_match() -> TestResult {
  let suite: GuessParity = read_json("parity/guess-traces.json")?;
  for check in suite.snapshot_checks {
    assert_eq!(check.snapshot.is_playing(), check.expected_is_playing);
    assert_eq!(check.snapshot.match_result(), check.expected_match_result);
    assert_eq!(check.snapshot.rank_of(&check.user_id), check.expected_rank);
    let blur = GameSnapshot::blur_radius(check.blur_remaining_secs, check.blur_length_secs);
    assert!((blur - check.expected_blur).abs() < 1e-9);
  }
  for trace in &suite.session_traces {
    run_guess_session_trace(trace)?;
  }
  Ok(())
}

fn run_guess_session_trace(trace: &GuessSessionTrace) -> TestResult {
  let mut state = GuessState::new(trace.max_auto_reconnect);
  for step in &trace.steps {
    match json_str(step, "op")? {
      "beginJoin" => drop(state.begin_join(json_str(step, "room")?)),
      "joinFailed" => {
        let delay = state.join_failed(json_str(step, "message")?);
        assert_eq!(
          delay,
          step
            .get("expectedRetryDelayMs")
            .and_then(serde_json::Value::as_u64),
          "{}",
          trace.name
        );
      }
      "joined" => state.joined(
        json_str(step, "room")?,
        step
          .get("userId")
          .and_then(serde_json::Value::as_str)
          .map(str::to_owned),
      ),
      "onMessage" => {
        let generation = json_u64(step, "generation")?;
        let msg: GameMessage =
          serde_json::from_value(step.get("message").ok_or("missing message")?.clone())?;
        drop(state.on_message(generation, msg));
      }
      "setDraft" => {
        state.set_draft(json_str(step, "text")?);
        assert_eq!(state.draft(), json_str(step, "expectedDraft")?);
      }
      "prepareSubmit" => {
        let sent = state.prepare_submit();
        assert_eq!(
          sent.as_deref(),
          step
            .get("expectedSubmitted")
            .and_then(serde_json::Value::as_str)
        );
      }
      "onDisconnect" => {
        let delay = state.on_disconnect(json_u64(step, "generation")?, json_str(step, "reason")?);
        assert_eq!(
          delay,
          step
            .get("expectedRetryDelayMs")
            .and_then(serde_json::Value::as_u64),
          "{}",
          trace.name
        );
      }
      "leave" => drop(state.leave()),
      other => return Err(format!("unknown guess op: {other}").into()),
    }
    assert_guess_step_state(&trace.name, &state, step);
  }
  Ok(())
}

fn assert_guess_step_state(name: &str, state: &GuessState, step: &serde_json::Value) {
  if let Some(expected_gen) = step
    .get("expectedGeneration")
    .and_then(serde_json::Value::as_u64)
  {
    assert_eq!(state.generation(), expected_gen, "{name}");
  }
  if let Some(expected_conn) = step
    .get("expectedConnected")
    .and_then(serde_json::Value::as_bool)
  {
    assert_eq!(state.connected(), expected_conn, "{name}");
  }
  if let Some(expected_wrong) = step
    .get("expectedWasWrong")
    .and_then(serde_json::Value::as_bool)
  {
    assert_eq!(state.was_wrong(), expected_wrong, "{name}");
  }
  if let Some(expected_playing) = step
    .get("expectedIsPlaying")
    .and_then(serde_json::Value::as_bool)
  {
    assert_eq!(state.is_playing(), expected_playing, "{name}");
  }
  if let Some(expected_confirm) = step
    .get("expectedNeedsLeaveConfirmation")
    .and_then(serde_json::Value::as_bool)
  {
    assert_eq!(state.needs_leave_confirmation(), expected_confirm, "{name}");
  }
  if let Some(notice_val) = step.get("expectedNotice") {
    assert_eq!(state.notice(), notice_val.as_str(), "{name}");
  }
  if let Some(room_val) = step.get("expectedRoom") {
    assert_eq!(state.room(), room_val.as_str(), "{name}");
  }
}
