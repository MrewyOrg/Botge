//! Sends signed requests directly through the Axum router with temporary storage and fake OAuth.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Fixture failures and assertion panics describe test failures"
)]

use std::{
  assert_matches,
  sync::atomic::{AtomicUsize, Ordering},
};

use anyhow::Context as _;
use axum::{
  body::{Body, to_bytes},
  extract::ws::Message as Frame,
  http::{Method, Request},
};
use base64::{Engine as _, engine::general_purpose::STANDARD};
use botge_domain::settings::VoiceSettings;
use ed25519_dalek::{Signer as _, SigningKey};
use serde_json::{Value, json};
use tower::ServiceExt as _;

use super::*;

/// Maps test authorization codes to fixed identities and guild permissions.
///
/// `admin` can change settings, `manager` carries role 42, and `member` has no elevated role.
/// The counter measures guild authorization independently of provider lookups.
pub(super) struct TestAccess(Arc<AtomicUsize>);

/// In this fixture, a code exchanges for a token with the same text, naming a fixed identity.
fn fixture_identity(credential: &Credential) -> &str {
  credential.token()
}

/// Moves a scenario's `code` field into the bearer header the Activity would send after
/// exchanging it. `/auth` bodies keep their code, because that route exchanges it.
fn with_bearer(path: &str, body: &Value) -> (Value, Option<String>) {
  let Some(code) = body.get("code").and_then(Value::as_str) else {
    return (body.clone(), None);
  };
  if path == "/auth" {
    return (body.clone(), None);
  }
  let bearer = format!("Bearer {code}");
  let mut body = body.clone();
  if let Some(fields) = body.as_object_mut() {
    fields.remove("code");
  }
  (body, Some(bearer))
}

#[expect(
  clippy::unused_async_trait_impl,
  reason = "Fixture counters and identity checks run when the returned future is polled"
)]
impl GuildAccess for TestAccess {
  async fn exchange_code(&self, code: &str) -> Result<AccessToken, botge_app::access::AccessError> {
    // `stall` stands for a Discord exchange that never answers.
    if code == "stall" {
      std::future::pending::<()>().await;
    }
    self.user_id(&Credential::new(code.into())).await?;
    Ok(AccessToken {
      access_token: code.into(),
      expires_in: 3600,
    })
  }

  async fn user_id(
    &self,
    credential: &Credential,
  ) -> Result<NonZeroU64, botge_app::access::AccessError> {
    let code = fixture_identity(credential);
    match code {
      "admin" => Ok(NonZeroU64::MIN),
      "member" => Ok(NonZeroU64::MAX),
      "manager" => Ok(NonZeroU64::MIN.saturating_add(1)),
      _ => Err(botge_app::access::AccessError::UNAUTHORIZED),
    }
  }

  async fn membership(
    &self,
    _guild: NonZeroU64,
    credential: &Credential,
  ) -> Result<Membership, botge_app::access::AccessError> {
    let code = fixture_identity(credential);
    self.0.fetch_add(1, Ordering::Relaxed);
    match code {
      "admin" | "manager" | "member" => Ok(Membership {
        administrator: code == "admin",
        roles: if code == "manager" {
          vec!["42".into()]
        } else {
          vec![]
        },
        available_roles: vec![GuildRole {
          id: "42".into(),
          name: "Emote manager".into(),
        }],
      }),
      _ => Err(botge_app::access::AccessError::UNAUTHORIZED),
    }
  }
  async fn voice_channels(
    &self,
    _guild: NonZeroU64,
    credential: &Credential,
  ) -> Result<Vec<VoiceChannel>, botge_app::access::AccessError> {
    self.0.fetch_add(1, Ordering::Relaxed);
    let code = fixture_identity(credential);
    match code {
      "admin" => Ok(vec![VoiceChannel {
        id: "42".into(),
        name: "Voice".into(),
      }]),
      "member" => Err(botge_app::access::AccessError::FORBIDDEN),
      _ => Err(botge_app::access::AccessError::UNAUTHORIZED),
    }
  }

  async fn guilds(
    &self,
    credential: &Credential,
  ) -> Result<Vec<SharedGuild>, botge_app::access::AccessError> {
    let code = fixture_identity(credential);
    match code {
      "admin" | "member" => Ok(vec![SharedGuild {
        id: "1".into(),
        name: "Fixture".into(),
        icon: None,
        administrator: code == "admin",
      }]),
      _ => Err(botge_app::access::AccessError::UNAUTHORIZED),
    }
  }
}

/// Owns the router, signing key, and temporary database for a single test.
pub(super) struct Fixture {
  _directory: tempfile::TempDir,
  pub(super) store: Arc<Store>,
  pub(super) changed: Arc<Notify>,
  pub(super) membership_calls: Arc<AtomicUsize>,
  pub(super) application: Arc<Application>,
  router: Router,
  key: SigningKey,
}

impl Fixture {
  /// Builds the same shared services for deterministic checks below the HTTP adapter.
  pub(super) fn state(&self) -> anyhow::Result<Activity<TestAccess>> {
    Ok(Activity {
      access: TestAccess(Arc::clone(&self.membership_calls)),
      proxy: ProxyAuthenticator::new(&hex::encode(self.key.verifying_key().as_bytes()))?,
      application: Arc::new(Application::new(
        botge_domain::providers::Providers::default(),
        Arc::clone(&self.store),
      )?),
      voice_changed: Arc::clone(&self.changed),
      slots: Semaphore::new(8),
      sockets: Arc::new(Semaphore::new(GAME_SOCKETS)),
      sessions: Sessions::default(),
      now: unix_seconds,
    })
  }

  pub(super) fn new() -> anyhow::Result<Self> {
    Self::with_emotes(None)
  }

  /// Enables individual 7TV additions only when the caller supplies a local provider origin.
  pub(super) fn with_emotes(origin: Option<reqwest::Url>) -> anyhow::Result<Self> {
    let directory = tempfile::tempdir()?;
    let store = Arc::new(Store::open(&directory.path().join("botge.redb"))?);
    let changed = Arc::new(Notify::new());
    let key = SigningKey::from_bytes(&[17; 32]);
    let proxy = ProxyAuthenticator::new(&hex::encode(key.verifying_key().as_bytes()))?;
    let mut application = Application::new(
      botge_domain::providers::Providers {
        seven_added: origin.is_some(),
        ..Default::default()
      },
      Arc::clone(&store),
    )?;
    if let Some(origin) = origin {
      application.set_game_cache(Some(origin.clone()));
      application.use_provider_fixture(origin);
    }
    let application = Arc::new(application);
    let membership_calls = Arc::new(AtomicUsize::new(0));
    let router = router(
      Arc::clone(&application),
      Arc::clone(&changed),
      proxy,
      TestAccess(Arc::clone(&membership_calls)),
      AppApi::Enabled,
    );
    Ok(Self {
      _directory: directory,
      store,
      changed,
      membership_calls,
      application,
      router,
      key,
    })
  }

  /// Posts JSON with optional proxy headers and checks the response's cache policy.
  ///
  /// Scenarios name the caller with a `code` field; see [`with_bearer`].
  pub(super) async fn post(
    &self,
    path: &str,
    body: &Value,
    signed: bool,
  ) -> anyhow::Result<(StatusCode, Value)> {
    let (body, bearer) = with_bearer(path, body);
    self
      .post_with_token(path, &body, signed, bearer.as_deref())
      .await
  }

  pub(super) async fn post_with_token(
    &self,
    path: &str,
    body: &Value,
    signed: bool,
    token: Option<&str>,
  ) -> anyhow::Result<(StatusCode, Value)> {
    let mut request = Request::builder()
      .method(Method::POST)
      .uri(path)
      .header(header::CONTENT_TYPE, "application/json");
    if let Some(token) = token {
      request = request.header(header::AUTHORIZATION, token);
    }
    if signed {
      let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs();
      let payload = json!({ "created_at": now, "expires_at": now + 60 }).to_string();
      let signature = self.key.sign(payload.as_bytes());
      request = request
        .header("x-discord-proxy-payload", STANDARD.encode(payload))
        .header("x-signature-ed25519", STANDARD.encode(signature.to_bytes()))
        .header("x-signature-timestamp", now);
    }
    let response = self
      .router
      .clone()
      .oneshot(request.body(Body::from(body.to_string()))?)
      .await?;
    assert_eq!(
      response.headers().get(header::CACHE_CONTROL),
      Some(&header::HeaderValue::from_static("no-store"))
    );
    let status = response.status();
    let body = to_bytes(response.into_body(), 8192).await?;
    // Axum's extractor rejections are plain text; keep them readable instead of failing here.
    let body = serde_json::from_slice(&body)
      .unwrap_or_else(|_error| Value::String(String::from_utf8_lossy(&body).into_owned()));
    Ok((status, body))
  }
}

impl Fixture {
  /// The router, for scenarios that serve it over a loopback listener.
  pub(super) fn router(&self) -> Router {
    self.router.clone()
  }

  /// Proxy signature headers that are valid for the next minute.
  pub(super) fn signature(&self) -> anyhow::Result<[(&'static str, String); 3]> {
    let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs();
    let payload = json!({ "created_at": now, "expires_at": now + 60 }).to_string();
    let signature = self.key.sign(payload.as_bytes());
    Ok([
      ("x-discord-proxy-payload", STANDARD.encode(payload)),
      ("x-signature-ed25519", STANDARD.encode(signature.to_bytes())),
      ("x-signature-timestamp", now.to_string()),
    ])
  }

  /// Sends a GET with optional proxy headers and returns the status, content type and body.
  pub(super) async fn get(
    &self,
    path: &str,
    signed: bool,
  ) -> anyhow::Result<(StatusCode, Option<String>, Vec<u8>)> {
    self.get_as(path, signed, None).await
  }

  /// Sends a GET request, signed as the Activity's proxy and with an app's bearer as asked.
  pub(super) async fn get_as(
    &self,
    path: &str,
    signed: bool,
    bearer: Option<&str>,
  ) -> anyhow::Result<(StatusCode, Option<String>, Vec<u8>)> {
    let mut request = Request::builder().method(Method::GET).uri(path);
    if let Some(bearer) = bearer {
      request = request.header(header::AUTHORIZATION, format!("Bearer {bearer}"));
    }
    if signed {
      for (name, value) in self.signature()? {
        request = request.header(name, value);
      }
    }
    let response = self
      .router
      .clone()
      .oneshot(request.body(Body::empty())?)
      .await?;
    let status = response.status();
    let kind = response
      .headers()
      .get(header::CONTENT_TYPE)
      .and_then(|value| value.to_str().ok())
      .map(str::to_owned);
    Ok((
      status,
      kind,
      to_bytes(response.into_body(), 8192).await?.into(),
    ))
  }
}

impl Fixture {
  /// Posts signed JSON with or without `Accept-Encoding: gzip`, returning the response encoding.
  pub(super) async fn content_encoding(
    &self,
    path: &str,
    body: &Value,
    accept_gzip: bool,
  ) -> anyhow::Result<Option<String>> {
    let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs();
    let payload = json!({ "created_at": now, "expires_at": now + 60 }).to_string();
    let signature = self.key.sign(payload.as_bytes());
    let (body, bearer) = with_bearer(path, body);
    let mut request = Request::builder()
      .method(Method::POST)
      .uri(path)
      .header(header::CONTENT_TYPE, "application/json")
      .header("x-discord-proxy-payload", STANDARD.encode(payload))
      .header("x-signature-ed25519", STANDARD.encode(signature.to_bytes()))
      .header("x-signature-timestamp", now);
    if let Some(bearer) = bearer {
      request = request.header(header::AUTHORIZATION, bearer);
    }
    if accept_gzip {
      request = request.header(header::ACCEPT_ENCODING, "gzip");
    }
    let response = self
      .router
      .clone()
      .oneshot(request.body(Body::from(body.to_string()))?)
      .await?;
    assert_eq!(response.status(), StatusCode::OK);
    Ok(
      response
        .headers()
        .get(header::CONTENT_ENCODING)
        .and_then(|value| value.to_str().ok())
        .map(str::to_owned),
    )
  }
}

fn validation_headers(key: &SigningKey) -> anyhow::Result<HeaderMap> {
  let payload = json!({"created_at":100,"expires_at":160}).to_string();
  let signature = key.sign(payload.as_bytes());
  Ok(
    Request::builder()
      .header("x-discord-proxy-payload", STANDARD.encode(payload))
      .header("x-signature-ed25519", STANDARD.encode(signature.to_bytes()))
      .header("x-signature-timestamp", 100)
      .body(())?
      .into_parts()
      .0
      .headers,
  )
}

#[test]
fn bounds_production_authentication_and_command_future_sizes() -> anyhow::Result<()> {
  crate::initialize_tls();
  let fixture = Fixture::new()?;
  let base = fixture.state()?;
  let http = Arc::new(serenity::http::Http::new("fixture"));
  let state = Arc::new(Activity {
    access: crate::discord::DiscordAccess::new(
      crate::discord::OAuthClient {
        application_id: NonZeroU64::MIN,
        secret: "fixture".into(),
      },
      serenity::all::UserId::new(42),
      Arc::clone(&http),
      crate::discord::Gateway {
        cache: Arc::new(serenity::cache::Cache::new()),
        ready: tokio::sync::watch::channel(true).1,
        members: crate::discord::MemberCache::default(),
      },
    )?,
    proxy: base.proxy,
    application: base.application,
    sockets: base.sockets,
    voice_changed: base.voice_changed,
    slots: base.slots,
    sessions: base.sessions,
    now: base.now,
  });
  // Creating these production-typed futures performs no Discord request; they are never polled.
  let authentication = authenticate(
    State(Arc::clone(&state)),
    Json(Authorize {
      code: "fixture".into(),
      _guild_id: serde::de::IgnoredAny,
    }),
  );
  let commands = crate::commands::Commands::new(Arc::clone(&state.application), None);
  let interaction = serde_json::from_value(json!({
    "id":"9", "application_id":"42", "type":2,
    "data":{"id":"7", "name":"emote-shortcuts", "type":1},
    "channel_id":"42", "token":"fixture", "version":1,
    "locale":"en-US", "entitlements":[], "attachment_size_limit":10_485_760,
    "user":crate::tests::user("3")
  }))?;
  let command = commands.respond(&http, interaction);
  // At most eight Activity requests are admitted. Keep each future below four memory pages;
  // growth beyond this budget requires a deliberate review of captured SDK/request state.
  for (name, bytes) in [
    ("authentication", size_of_val(&authentication)),
    ("command", size_of_val(&command)),
  ] {
    assert!(bytes <= 16 * 1024, "{name} future grew to {bytes} bytes");
    println!("{name} future: {bytes} bytes");
  }
  Ok(())
}

#[tokio::test]
async fn maps_database_failures_and_bounds_concurrent_requests() -> anyhow::Result<()> {
  let fixture = Fixture::new()?;
  let mut state = Activity {
    access: TestAccess(Arc::new(AtomicUsize::new(0))),
    proxy: ProxyAuthenticator::new(&hex::encode(fixture.key.verifying_key().as_bytes()))?,
    application: Arc::new(Application::new(
      botge_domain::providers::Providers::default(),
      Arc::clone(&fixture.store),
    )?),
    voice_changed: Arc::clone(&fixture.changed),
    slots: Semaphore::new(1),
    sockets: Arc::new(Semaphore::new(GAME_SOCKETS)),
    sessions: Sessions::default(),
    now: || Ok(100),
  };
  let now = 100_u64;
  let payload = json!({"created_at":now,"expires_at":now + 60}).to_string();
  let signature = fixture.key.sign(payload.as_bytes());
  let headers = Request::builder()
    .header(header::AUTHORIZATION, "Bearer admin")
    .header("x-discord-proxy-payload", STANDARD.encode(payload))
    .header("x-signature-ed25519", STANDARD.encode(signature.to_bytes()))
    .header("x-signature-timestamp", now)
    .body(())?
    .into_parts()
    .0
    .headers;
  let (_, _, permit) = state
    .validate(&headers, "1")
    .map_err(|error| anyhow::anyhow!(error.1))?;
  let error = state
    .validate(&headers, "1")
    .err()
    .context("request limit was not enforced")?;
  assert_eq!(error.0, StatusCode::SERVICE_UNAVAILABLE);
  drop(permit);
  assert_matches!(state.validate(&headers, "1").map(|_| ()), Ok(()));
  assert_matches!(state.verify_proxy(&headers), Ok(()));
  state.now = || Ok(200);
  let error = state
    .verify_proxy(&headers)
    .err()
    .context("expired signature accepted")?;
  assert_eq!(error.0, StatusCode::UNAUTHORIZED);
  state.now = || {
    UNIX_EPOCH
      .duration_since(UNIX_EPOCH + Duration::from_secs(1))
      .map(|value| value.as_secs())
  };
  let error = state
    .verify_proxy(&headers)
    .err()
    .context("clock failure accepted")?;
  assert_eq!(error.0, StatusCode::INTERNAL_SERVER_ERROR);
  Ok(())
}

#[tokio::test]
async fn exchanges_codes_and_reuses_tokens_without_skipping_write_authorization()
-> anyhow::Result<()> {
  let fixture = Fixture::new()?;
  let body = json!({"guildId":"1", "code":"admin"});
  assert_eq!(
    fixture.post("/auth", &body, false).await?.0,
    StatusCode::UNAUTHORIZED
  );
  let (status, token) = fixture.post("/auth", &body, true).await?;
  assert_eq!(status, StatusCode::OK);
  assert_eq!(token, json!({"accessToken":"admin", "expiresIn":3600}));
  let voice = json!({"channelId":null,"statusEnabled":false,"statusEmoji":null});
  let change = json!({"guildId":"1","voice":voice});
  for _ in 0..3 {
    assert_eq!(
      fixture
        .post_with_token("/settings/voice", &change, true, Some("Bearer admin"))
        .await?
        .0,
      StatusCode::OK
    );
  }
  assert_eq!(fixture.membership_calls.load(Ordering::Relaxed), 3);
  for (token, status) in [
    ("Bearer member", StatusCode::FORBIDDEN),
    ("Bearer expired", StatusCode::UNAUTHORIZED),
    ("Bearer ", StatusCode::BAD_REQUEST),
    ("Basic admin", StatusCode::BAD_REQUEST),
    ("Bearer invalid token", StatusCode::BAD_REQUEST),
  ] {
    assert_eq!(
      fixture
        .post_with_token("/settings/voice", &change, true, Some(token))
        .await?
        .0,
      status
    );
  }
  assert_eq!(
    fixture
      .post_with_token("/auth", &json!({"guildId":"1"}), true, Some("Bearer admin"))
      .await?
      .0,
    StatusCode::UNPROCESSABLE_ENTITY,
    "the auth route needs a code, not a bearer token"
  );
  // The token is not bound to a guild (RULE-003): the body needs only the code, and the
  // `guildId` older Activity builds send is ignored, even when malformed.
  for body in [
    json!({"code":"admin"}),
    json!({"guildId":"not-a-guild", "code":"admin"}),
  ] {
    assert_eq!(fixture.post("/auth", &body, true).await?.0, StatusCode::OK);
  }
  assert_eq!(
    fixture
      .post("/auth", &json!({"code":"admin", "extra":true}), true)
      .await?
      .0,
    StatusCode::UNPROCESSABLE_ENTITY,
    "unknown fields are still refused"
  );
  for code in ["", "invalid code", &"a".repeat(513)] {
    let body = json!({"code":code});
    assert_eq!(
      fixture.post("/auth", &body, true).await?.0,
      StatusCode::BAD_REQUEST
    );
  }
  // Only the auth route exchanges codes; other routes refuse one instead of exchanging it.
  for headers in [None, Some("Bearer admin")] {
    let body = json!({"guildId":"1","code":"admin","voice":voice});
    assert_ne!(
      fixture
        .post_with_token("/settings/voice", &body, true, headers)
        .await?
        .0,
      StatusCode::OK
    );
  }
  assert_eq!(
    fixture.store.voice_settings(NonZeroU64::MIN)?,
    serde_json::from_value(voice)?
  );
  Ok(())
}

#[tokio::test]
async fn rejects_unsigned_unauthorized_and_invalid_changes() -> anyhow::Result<()> {
  let fixture = Fixture::new()?;
  for (signed, code, channel, expected) in [
    (false, "admin", "42", StatusCode::UNAUTHORIZED),
    (true, "expired", "42", StatusCode::UNAUTHORIZED),
    (true, "member", "42", StatusCode::FORBIDDEN),
    (true, "invalid code", "42", StatusCode::BAD_REQUEST),
    (true, "", "42", StatusCode::BAD_REQUEST),
    (true, &"a".repeat(2049), "42", StatusCode::BAD_REQUEST),
    (true, "admin", "0", StatusCode::BAD_REQUEST),
    (true, "admin", "43", StatusCode::BAD_REQUEST),
  ] {
    let (status, body) = fixture.post("/settings/voice", &json!({
            "guildId": "1", "code": code, "voice": { "channelId": channel, "statusEnabled": false, "statusEmoji": null }
        }), signed).await?;
    assert_eq!(status, expected);
    // Only a rejected OAuth credential asks the Activity to renew; a bad proxy signature does not.
    let renew = signed && code == "expired";
    assert_eq!(body.get("code") == Some(&json!("oauth_expired")), renew);
  }
  assert_eq!(
    fixture.store.voice_settings(NonZeroU64::MIN)?,
    VoiceSettings::default()
  );
  let metrics = fixture.application.render_metrics();
  for (status, count) in [(401, 2), (403, 1), (400, 5)] {
    let series = format!(
      "botge_activity_requests_total{{route=\"/settings/voice\",status=\"{status}\"}} {count}\n"
    );
    assert!(metrics.contains(&series), "{series}");
  }
  Ok(())
}

#[test]
fn limits_each_credential_without_blocking_other_sessions() -> anyhow::Result<()> {
  let fixture = Fixture::new()?;
  let mut state = fixture.state()?;
  state.now = || Ok(100);
  let admit = |secret: &str| state.admit(secret);
  let mut held = Vec::new();
  for _ in 0..SESSION_SLOTS {
    held.push(admit("first").map_err(|error| anyhow::anyhow!(error.1))?);
  }
  let error = admit("first")
    .err()
    .context("session limit was not enforced")?;
  assert_eq!(error.0, StatusCode::TOO_MANY_REQUESTS);
  // A rejected session request must not consume a shared slot.
  assert_eq!(state.slots.available_permits(), 8 - SESSION_SLOTS);
  let other = admit("second").map_err(|error| anyhow::anyhow!(error.1))?;
  held.pop();
  assert_matches!(admit("first").map(drop), Ok(()));
  drop(held);
  drop(other);
  let finished = state
    .sessions
    .active
    .lock()
    .unwrap_or_else(PoisonError::into_inner)
    .is_empty();
  assert!(finished, "finished sessions must not stay in memory");
  Ok(())
}

#[test]
fn requires_a_well_formed_bearer_token_before_admission() -> anyhow::Result<()> {
  let fixture = Fixture::new()?;
  let mut state = fixture.state()?;
  state.now = || Ok(100);
  let mut headers = validation_headers(&fixture.key)?;
  let error = state
    .validate(&headers, "1")
    .err()
    .context("request without a bearer token accepted")?;
  assert_eq!(error.0, StatusCode::BAD_REQUEST);
  for token in [
    "Bearer a!".to_owned(),
    format!("Bearer {}", "a".repeat(2049)),
  ] {
    headers.insert(
      header::AUTHORIZATION,
      header::HeaderValue::from_str(&token)?,
    );
    let error = state
      .validate(&headers, "1")
      .err()
      .context("invalid bearer accepted")?;
    assert_eq!(error.0, StatusCode::BAD_REQUEST);
  }
  headers.insert(
    header::AUTHORIZATION,
    header::HeaderValue::from_bytes(&[0xff])?,
  );
  assert_matches!(state.validate(&headers, "1"), Err(_));
  headers.insert(
    header::AUTHORIZATION,
    header::HeaderValue::from_str(&format!("Bearer {}", "a".repeat(2048)))?,
  );
  assert_matches!(state.validate(&headers, "1"), Ok(_));
  state.slots.close();
  let error = state
    .validate(&headers, "1")
    .err()
    .context("closed admission accepted request")?;
  assert_eq!(error.0, StatusCode::SERVICE_UNAVAILABLE);
  Ok(())
}

#[tokio::test]
async fn every_catalog_route_rejects_unsigned_input_before_application_work() -> anyhow::Result<()>
{
  let fixture = Fixture::new()?;
  for (path, body) in [
    ("/catalog", json!({"guildId":"1","code":"admin"})),
    (
      "/emotes",
      json!({"guildId":"1","code":"admin","emoteId":"01234567890123456789012345"}),
    ),
    (
      "/emotes/remove",
      json!({"guildId":"1","code":"admin","emoteId":"01234567890123456789012345"}),
    ),
    (
      "/emotes/batch",
      json!({"guildId":"1","code":"admin","action":"remove","emoteIds":["01234567890123456789012345"]}),
    ),
    (
      "/settings/emotes/read",
      json!({"guildId":"1","code":"admin"}),
    ),
    (
      "/settings/emotes",
      json!({"guildId":"1","code":"admin","emotes":{}}),
    ),
  ] {
    assert_eq!(
      fixture.post(path, &body, false).await?.0,
      StatusCode::UNAUTHORIZED,
      "{path}"
    );
  }
  assert_eq!(fixture.membership_calls.load(Ordering::Relaxed), 0);
  Ok(())
}

#[tokio::test]
async fn app_routes_reject_requests_without_a_bearer_token() -> anyhow::Result<()> {
  let fixture = Fixture::new()?;
  let emote = "01234567890123456789012345";
  // Without the proxy layer, each handler's own validation is the first check on the app API.
  for (path, body) in [
    ("/app/v1/catalog", json!({"guildId":"1"})),
    ("/app/v1/emotes", json!({"guildId":"1","emoteId":emote})),
    (
      "/app/v1/emotes/remove",
      json!({"guildId":"1","emoteId":emote}),
    ),
    (
      "/app/v1/emotes/batch",
      json!({"guildId":"1","action":"remove","emoteIds":[emote]}),
    ),
    ("/app/v1/settings/emotes/read", json!({"guildId":"1"})),
    (
      "/app/v1/settings/emotes",
      json!({"guildId":"1","emotes":{}}),
    ),
    ("/app/v1/settings/border/read", json!({"guildId":"1"})),
    ("/app/v1/settings/border", json!({"guildId":"1","color":""})),
  ] {
    assert_eq!(
      fixture.post_with_token(path, &body, false, None).await?.0,
      StatusCode::BAD_REQUEST,
      "{path}"
    );
  }
  assert_eq!(fixture.membership_calls.load(Ordering::Relaxed), 0);
  // A token Discord no longer accepts fails when the border read identifies its owner.
  let (status, body) = fixture
    .post_with_token(
      "/app/v1/settings/border/read",
      &json!({"guildId":"1"}),
      false,
      Some("Bearer expired"),
    )
    .await?;
  assert_eq!(status, StatusCode::UNAUTHORIZED);
  assert_eq!(body.get("code"), Some(&json!("oauth_expired")));
  Ok(())
}

#[tokio::test]
async fn app_routes_use_bearer_tokens_without_a_proxy_signature() -> anyhow::Result<()> {
  let fixture = Fixture::new()?;
  let voice = json!({"channelId":"42","statusEnabled":false,"statusEmoji":null});
  let change = json!({"guildId":"1","voice":voice});
  // The app sends no Discord proxy signature; its bearer token is still checked per request.
  for (token, status) in [
    (Some("Bearer admin"), StatusCode::OK),
    (Some("Bearer member"), StatusCode::FORBIDDEN),
    (Some("Bearer expired"), StatusCode::UNAUTHORIZED),
    (None, StatusCode::BAD_REQUEST),
  ] {
    let (actual, body) = fixture
      .post_with_token("/app/v1/settings/voice", &change, false, token)
      .await?;
    assert_eq!(actual, status, "{token:?}");
    assert_eq!(
      body.get("code") == Some(&json!("oauth_expired")),
      token == Some("Bearer expired")
    );
  }
  assert_eq!(
    fixture.store.voice_settings(NonZeroU64::MIN)?,
    serde_json::from_value(voice)?
  );
  // The Activity routes still demand the signature, even with a valid token.
  assert_eq!(
    fixture
      .post_with_token("/settings/voice", &change, false, Some("Bearer admin"))
      .await?
      .0,
    StatusCode::UNAUTHORIZED
  );
  // The app exchanges its own code with Discord, so there is no app exchange route.
  assert_eq!(
    fixture
      .post(
        "/app/v1/auth",
        &json!({"guildId":"1","code":"admin"}),
        false
      )
      .await?
      .0,
    StatusCode::NOT_FOUND
  );
  // Apps send their bearer with round images, so the app route refuses a request without it.
  assert_eq!(
    fixture.get("/app/v1/game/image/unknown", false).await?.0,
    StatusCode::BAD_REQUEST
  );
  assert_eq!(
    fixture
      .get_as("/app/v1/game/image/unknown", false, Some("admin"))
      .await?
      .0,
    StatusCode::NOT_FOUND
  );
  assert_eq!(
    fixture.get("/game/image/unknown", false).await?.0,
    StatusCode::UNAUTHORIZED
  );
  let metrics = fixture.application.render_metrics();
  let series = "botge_activity_requests_total{route=\"/app/v1/settings/voice\",status=\"200\"} 1\n";
  assert!(metrics.contains(series), "{series}");
  Ok(())
}

#[tokio::test]
async fn lists_shared_servers_for_the_app_server_picker() -> anyhow::Result<()> {
  let fixture = Fixture::new()?;
  let (status, body) = fixture
    .post_with_token("/app/v1/guilds", &json!({}), false, Some("Bearer member"))
    .await?;
  assert_eq!(status, StatusCode::OK);
  assert_eq!(
    body,
    json!({"guilds":[{"id":"1","name":"Fixture","icon":null,"administrator":false}]})
  );
  for (token, status) in [
    (Some("Bearer expired"), StatusCode::UNAUTHORIZED),
    (Some("Bearer a!"), StatusCode::BAD_REQUEST),
    (None, StatusCode::BAD_REQUEST),
  ] {
    assert_eq!(
      fixture
        .post_with_token("/app/v1/guilds", &json!({}), false, token)
        .await?
        .0,
      status
    );
  }
  // The server list is an app route only.
  assert_eq!(
    fixture
      .post_with_token("/guilds", &json!({}), true, Some("Bearer member"))
      .await?
      .0,
    StatusCode::NOT_FOUND
  );
  Ok(())
}

#[tokio::test]
async fn serves_no_app_routes_unless_the_operator_enables_them() -> anyhow::Result<()> {
  let fixture = Fixture::new()?;
  let router = router(
    Arc::clone(&fixture.application),
    Arc::clone(&fixture.changed),
    ProxyAuthenticator::new(&hex::encode(fixture.key.verifying_key().as_bytes()))?,
    TestAccess(Arc::clone(&fixture.membership_calls)),
    AppApi::Disabled,
  );
  for path in ["/app/v1/guilds", "/app/v1/catalog"] {
    let request = Request::builder()
      .method(Method::POST)
      .uri(path)
      .header(header::CONTENT_TYPE, "application/json")
      .header(header::AUTHORIZATION, "Bearer admin")
      .body(Body::from(r#"{"guildId":"1"}"#))?;
    let response = router.clone().oneshot(request).await?;
    assert_eq!(response.status(), StatusCode::NOT_FOUND, "{path}");
  }
  assert_eq!(fixture.membership_calls.load(Ordering::Relaxed), 0);
  Ok(())
}

/// An in-memory connection whose deliveries can be made to fail.
pub(super) struct Wire {
  pub(super) incoming: tokio::sync::mpsc::UnboundedReceiver<Result<Frame, axum::Error>>,
  pub(super) outgoing: tokio::sync::mpsc::UnboundedSender<Frame>,
  pub(super) broken: Arc<std::sync::atomic::AtomicBool>,
}

impl socket::Connection for Wire {
  fn receive(&mut self) -> impl Future<Output = Option<Result<Frame, axum::Error>>> + Send {
    self.incoming.recv()
  }

  fn deliver(&mut self, message: Frame) -> impl Future<Output = Result<(), axum::Error>> + Send {
    std::future::ready(if self.broken.load(Ordering::Relaxed) {
      Err(axum::Error::new(std::io::Error::other("closed")))
    } else {
      self.outgoing.send(message).map_err(axum::Error::new)
    })
  }
}

#[test]
fn maps_rate_limits_to_too_many_requests() {
  let error = ApiError::from(botge_app::access::AccessError::RATE_LIMITED);
  assert_eq!(error.0, StatusCode::TOO_MANY_REQUESTS);
}

#[tokio::test(start_paused = true)]
async fn answers_bad_gateway_when_the_code_exchange_stalls() -> anyhow::Result<()> {
  let fixture = Fixture::new()?;
  let body = json!({"guildId":"1","code":"stall"});
  assert_eq!(
    fixture.post("/auth", &body, true).await?.0,
    StatusCode::BAD_GATEWAY
  );
  Ok(())
}
