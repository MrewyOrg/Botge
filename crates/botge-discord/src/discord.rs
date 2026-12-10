//! Adapts Discord gateway events and OAuth responses to Botge's commands and Activity API.
//!
//! [`OAuthClient`] groups one application's identity and secret. [`DiscordAccess`] shares a bounded
//! transport and keeps each Activity request cheap. Guilds and members come from the gateway cache,
//! which the `GUILDS` and privileged `GUILD_MEMBERS` intents keep current, so their changes apply
//! at once. A member the cache lacks is fetched over REST and reused for [`MEMBER_CACHE_TTL`], or
//! until the gateway reports them removed or banned. The account behind a token is identified when
//! Botge exchanges the code and reused for [`IDENTITY_CACHE_TTL`], so a revoked token stops working
//! within that window. Only tokens Discord issued to Botge's own application with the `identify`
//! scope are accepted. Denials (a rejected token or a non-member) are reused for
//! [`DENIAL_CACHE_TTL`], so repeated attempts do not add to Discord's invalid-request limit; other
//! failures are never cached. When Discord rate-limits an OAuth call, OAuth calls pause until its
//! retry window ends. OAuth transport/decode failures are sanitized before they reach logs or HTTP
//! responses. Gateway callbacks route interactions to commands and notify the voice worker when
//! readiness changes.

use std::{
  hash::{BuildHasher as _, RandomState},
  num::NonZeroU64,
  sync::{Arc, Mutex, OnceLock, PoisonError},
  time::{Duration, Instant},
};

use reqwest::StatusCode;
use serde::Deserialize;
use serenity::{
  all::{ActivityData, Guild, GuildId, Member, UserId},
  cache::Cache,
  http::Http,
};
use tokio::sync::watch;

use botge_app::access::{AccessError as ApiError, AccessToken, Credential, FailureKind};

use botge_domain::settings::discord_id;

mod cache;
mod events;
mod guild;

use cache::Expiring;
pub use cache::MemberCache;
pub use events::{Events, InteractionHandler};
use guild::guild_access_error;

/// OAuth application identity configured together to avoid mismatched constructor arguments.
pub struct OAuthClient {
  /// The configured Discord application ID.
  pub application_id: NonZeroU64,
  /// The OAuth client secret, never logged or persisted.
  pub secret: String,
}

/// Text Botge shows as "Watching …" on its Discord profile.
pub const STATUS: &str = "github.com/MrewyOrg/Botge";

/// Builds the watching status sent when the gateway identifies, so every connection shows it.
#[must_use]
pub fn presence() -> ActivityData {
  ActivityData::watching(STATUS)
}

/// How long a member record fetched over REST is reused.
pub const MEMBER_CACHE_TTL: Duration = Duration::from_secs(30);
/// How long the account behind an Activity access token is reused without asking Discord.
///
/// A token revoked on Discord's side, or stolen and then revoked, stops working within this
/// window. Membership and roles are checked on every request regardless.
pub const IDENTITY_CACHE_TTL: Duration = Duration::from_mins(5);
/// How long a denial is reused, capped by the window of the record it replaces.
///
/// Discord temporarily blocks a client IP after too many 401, 403 and 429 answers, so repeated
/// requests from someone who is denied are answered locally for a short time.
pub const DENIAL_CACHE_TTL: Duration = Duration::from_secs(10);
/// The longest OAuth pause taken from a rate-limit answer; longer requests are cut to this.
const MAX_OAUTH_PAUSE: Duration = Duration::from_secs(60);
/// Answers requests for a guild the gateway has not delivered yet.
const STARTING: ApiError = ApiError(
  FailureKind::Upstream,
  "Botge is still connecting to Discord. Try again shortly.",
);
/// Member records and token identities kept at once.
const USER_CACHE_LIMIT: usize = 4096;
/// Servers checked when listing the caller's shared servers; Botge rarely joins more.
const MAX_LISTED_GUILDS: usize = 200;
/// Membership lookups that may wait on Discord's REST API at once while listing servers.
const GUILD_LOOKUPS: usize = 4;

/// Exchanges Activity authorization codes and uses the bot client to check guild permissions.
pub struct DiscordAccess {
  application_id: NonZeroU64,
  secret: String,
  bot_user: UserId,
  http: Arc<Http>,
  // Shared connection settings only; credentials belong to individual requests.
  transport: &'static reqwest::Client,
  /// Members the gateway cache lacks; `None` records that the user is not a member.
  members: MemberCache,
  member_ttl: Duration,
  /// Accounts keyed by a keyed hash of the access token; the token itself is not kept.
  /// `None` records that Discord rejected the token.
  identities: Expiring<u64, Option<UserId>>,
  token_hasher: RandomState,
  identity_ttl: Duration,
  /// When the current OAuth rate-limit pause ends.
  oauth_paused_until: Mutex<Option<Instant>>,
  /// The gateway cache of guilds, channels, roles and members.
  gateway: Arc<Cache>,
  /// Whether the gateway has delivered its guild list since connecting.
  ready: watch::Receiver<bool>,
}

/// The gateway cache and readiness a [`DiscordAccess`] reads guilds from.
#[derive(Debug)]
pub struct Gateway {
  /// Kept current by the `GUILDS` and privileged `GUILD_MEMBERS` intents.
  pub cache: Arc<Cache>,
  /// True once the gateway is ready; guilds it lists then arrive shortly after.
  pub ready: watch::Receiver<bool>,
  /// REST member records; share it with [`Events::members`] so removals take effect at once.
  pub members: MemberCache,
}

impl DiscordAccess {
  /// Creates the OAuth client and reads guilds from the gateway cache.
  ///
  /// # Errors
  ///
  /// Returns an error if the shared Discord HTTP client cannot be initialized.
  pub fn new(
    oauth: OAuthClient,
    bot_user: UserId,
    http: Arc<Http>,
    gateway: Gateway,
  ) -> anyhow::Result<Self> {
    let transport = discord_client()?;
    Ok(Self {
      application_id: oauth.application_id,
      secret: oauth.secret,
      bot_user,
      http,
      transport,
      members: gateway.members,
      member_ttl: MEMBER_CACHE_TTL,
      identities: Expiring::new(USER_CACHE_LIMIT),
      token_hasher: RandomState::new(),
      identity_ttl: IDENTITY_CACHE_TTL,
      oauth_paused_until: Mutex::new(None),
      gateway: gateway.cache,
      ready: gateway.ready,
    })
  }

  /// How long a cached lookup is reused: its full window when found, a short one when denied.
  fn window<T>(window: Duration, value: Option<&T>) -> Duration {
    if value.is_some() {
      window
    } else {
      window.min(DENIAL_CACHE_TTL)
    }
  }

  /// Runs `read` on the gateway's copy of `id`.
  ///
  /// # Errors
  ///
  /// Returns a starting error while the gateway is not ready or has not delivered the guild
  /// yet, and a membership denial for a guild Botge is not in.
  fn read_guild<R>(&self, id: GuildId, read: impl FnOnce(&Guild) -> R) -> Result<R, ApiError> {
    if let Some(guild) = self.gateway.guild(id) {
      return Ok(read(&guild));
    }
    let starting = !*self.ready.borrow() || self.gateway.unavailable_guilds().get(&id).is_some();
    Err(if starting {
      STARTING
    } else {
      ApiError::NOT_MEMBER
    })
  }

  /// Returns a member from the gateway cache, or over REST when the cache lacks them.
  ///
  /// A REST copy is reused for [`MEMBER_CACHE_TTL`] and a denial for [`DENIAL_CACHE_TTL`].
  /// Concurrent misses may fetch twice; the last response is kept.
  ///
  /// # Errors
  ///
  /// Returns a membership denial, cached or fresh, or an uncached upstream error.
  async fn member(&self, guild: GuildId, user: UserId) -> Result<Arc<Member>, ApiError> {
    if let Some(member) = self.read_guild(guild, |cached| cached.members.get(&user).cloned())? {
      return Ok(Arc::new(member));
    }
    let key = (guild, user);
    let window = self.member_ttl;
    if let Some(member) = self
      .members
      .0
      .records
      .get(&key, |member| Self::window(window, member.as_ref()))
    {
      return member.ok_or(ApiError::NOT_MEMBER);
    }
    let mark = self.members.mark();
    match guild
      .member(&self.http, user)
      .await
      .map_err(guild_access_error)
    {
      Ok(member) => {
        let member = Arc::new(member);
        self
          .members
          .insert(mark, key, Some(Arc::clone(&member)), window);
        Ok(member)
      }
      Err(error) => {
        if error.0 == FailureKind::PermissionDenied {
          self.members.insert(mark, key, None, window);
        }
        Err(error)
      }
    }
  }

  /// Exchanges one code for an access token and its lifetime.
  ///
  /// # Errors
  ///
  /// An expired or rejected code prompts the Activity to authorize again. A rejected OAuth
  /// client is reported separately so the operator can check the application ID and secret.
  /// Other Discord request or decoding failures surface as upstream errors.
  async fn exchange_code(&self, code: &str) -> Result<AccessToken, ApiError> {
    #[derive(Deserialize)]
    struct Token {
      access_token: String,
      expires_in: u64,
    }
    let application_id = self.application_id.to_string();
    let request = self
      .transport
      .post("https://discord.com/api/v10/oauth2/token")
      .form(&[
        ("client_id", application_id.as_str()),
        ("client_secret", self.secret.as_str()),
        ("grant_type", "authorization_code"),
        ("code", code),
      ])
      .build()
      .map_err(oauth_error)?;
    let response = self.send_oauth(request).await?;
    if matches!(
      response.status(),
      StatusCode::BAD_REQUEST | StatusCode::UNAUTHORIZED
    ) {
      /// OAuth error code used to distinguish invalid credentials from an expired grant.
      #[derive(Deserialize)]
      struct Rejection {
        error: String,
      }
      let status = response.status();
      let reason = response
        .json::<Rejection>()
        .await
        .ok()
        .map(|reply| reply.error);
      if status == StatusCode::UNAUTHORIZED || reason.as_deref() == Some("invalid_client") {
        tracing::warn!(%status, message = "Discord rejected the Activity OAuth client");
        return Err(ApiError::OAUTH_CONFIGURATION);
      }
      tracing::warn!(%status, expired = reason.as_deref() == Some("invalid_grant"), message = "Discord rejected the Activity OAuth code");
      return Err(ApiError::UNAUTHORIZED);
    }
    let token: Token = response
      .error_for_status()
      .map_err(oauth_error)?
      .json()
      .await
      .map_err(oauth_error)?;
    // Identify the new token now, so the first request made with it needs no identity call. A
    // failure here leaves that request to identify it instead.
    if let Ok(Some(user)) = self.fetch_identity(&token.access_token).await {
      let key = self.token_hasher.hash_one(&token.access_token);
      self.identities.insert(key, Some(user), self.identity_ttl);
    }
    Ok(AccessToken {
      access_token: token.access_token,
      expires_in: token.expires_in,
    })
  }

  /// Resolves the account behind an access token.
  ///
  /// The account is reused for [`IDENTITY_CACHE_TTL`] after Discord confirms it, here or in
  /// [`Self::exchange_code`], and a rejection for [`DENIAL_CACHE_TTL`]. Entries are keyed by a
  /// keyed hash of the token, so a revoked token is rejected once its window ends. A 64-bit keyed
  /// hash makes a collision between two live tokens negligible, and callers cannot choose tokens
  /// that collide.
  ///
  /// # Errors
  ///
  /// Returns an authorization error for a revoked token or invalid identity; transport, HTTP,
  /// and response-decoding failures are mapped to client-safe API errors.
  async fn identify(&self, credential: &Credential) -> Result<UserId, ApiError> {
    let key = self.token_hasher.hash_one(credential.token());
    let window = self.identity_ttl;
    if let Some(user) = self
      .identities
      .get(&key, |user| Self::window(window, user.as_ref()))
    {
      return user.ok_or(ApiError::UNAUTHORIZED);
    }
    let user = self.fetch_identity(credential.token()).await?;
    self.identities.insert(key, user, window);
    user.ok_or(ApiError::UNAUTHORIZED)
  }

  /// Asks Discord which account authorized `token` for Botge; `None` means it is not accepted.
  ///
  /// `GET /oauth2/@me` describes the authorization behind a bearer token, including the
  /// application it was issued to. Only a token Discord issued to Botge's own application with
  /// the `identify` scope is accepted. A token another application obtained for the same user,
  /// which `GET /users/@me` would still answer, is treated like a rejected token.
  ///
  /// # Errors
  ///
  /// Returns an authorization error for an invalid account ID, and client-safe errors for
  /// transport, HTTP, and response-decoding failures.
  async fn fetch_identity(&self, token: &str) -> Result<Option<UserId>, ApiError> {
    /// The application a token was issued to.
    #[derive(Deserialize)]
    struct Application {
      id: String,
    }
    /// The account that granted the token; present only with the `identify` scope.
    #[derive(Deserialize)]
    struct Identity {
      id: String,
    }
    /// Discord's description of the current authorization.
    #[derive(Deserialize)]
    struct Authorization {
      application: Application,
      scopes: Vec<String>,
      user: Option<Identity>,
    }
    let request = self
      .transport
      .get("https://discord.com/api/v10/oauth2/@me")
      .bearer_auth(token)
      .build()
      .map_err(oauth_error)?;
    let response = self.send_oauth(request).await?;
    if response.status() == StatusCode::UNAUTHORIZED {
      return Ok(None);
    }
    let authorization: Authorization = response
      .error_for_status()
      .map_err(oauth_error)?
      .json()
      .await
      .map_err(oauth_error)?;
    if discord_id(&authorization.application.id) != Some(self.application_id) {
      tracing::warn!(message = "Rejected a Discord token issued to another application");
      return Ok(None);
    }
    let Some(user) = authorization
      .user
      .filter(|_| authorization.scopes.iter().any(|scope| scope == "identify"))
    else {
      tracing::warn!(message = "Rejected a Discord token without the identify scope");
      return Ok(None);
    };
    discord_id(&user.id)
      .map(|id| Some(UserId::new(id.get())))
      .ok_or(ApiError::UNAUTHORIZED)
  }

  /// Sends a request built from a fixed Discord endpoint, using loopback fixtures in tests.
  ///
  /// A 429 answer pauses every OAuth call for its `Retry-After` seconds, at least one second and
  /// at most [`MAX_OAUTH_PAUSE`]. Calls made during the pause fail without contacting Discord.
  /// The pause is shared because each token is identified at most once per identity window, so a
  /// 429 here reflects Botge's address or application rather than one user.
  ///
  /// # Errors
  ///
  /// Returns a rate-limit error during a pause or for a 429 answer, and a sanitized upstream
  /// error if the request fails. Other response statuses are interpreted by the caller.
  async fn send_oauth(&self, request: reqwest::Request) -> Result<reqwest::Response, ApiError> {
    let paused = *self
      .oauth_paused_until
      .lock()
      .unwrap_or_else(PoisonError::into_inner);
    if paused.is_some_and(|until| Instant::now() < until) {
      return Err(ApiError::RATE_LIMITED);
    }
    #[cfg(any(test, feature = "test-util"))]
    let request = crate::test_support::redirect_oauth(request, self.http.proxy.as_deref())?;
    let response = self.transport.execute(request).await.map_err(oauth_error)?;
    if response.status() == StatusCode::TOO_MANY_REQUESTS {
      let pause = response
        .headers()
        .get(reqwest::header::RETRY_AFTER)
        .and_then(|value| value.to_str().ok())
        .and_then(|value| value.trim().parse::<f64>().ok())
        .and_then(|seconds| Duration::try_from_secs_f64(seconds).ok())
        .unwrap_or(MAX_OAUTH_PAUSE)
        .clamp(Duration::from_secs(1), MAX_OAUTH_PAUSE);
      tracing::warn!(
        pause_seconds = pause.as_secs_f64(),
        message = "Discord rate-limited an OAuth request"
      );
      *self
        .oauth_paused_until
        .lock()
        .unwrap_or_else(PoisonError::into_inner) = Some(Instant::now() + pause);
      return Err(ApiError::RATE_LIMITED);
    }
    Ok(response)
  }
}

/// Shares one bounded, non-redirecting Discord transport independently of request state.
///
/// Concurrent first calls may each build a client, but only the first one stored is kept and
/// returned to every caller; configuration errors propagate.
///
/// # Errors
///
/// Returns the HTTP-client construction error; a failed initialization does not publish a
/// partial client and a later call can retry.
fn discord_client() -> Result<&'static reqwest::Client, reqwest::Error> {
  static CLIENT: OnceLock<reqwest::Client> = OnceLock::new();
  if let Some(client) = CLIENT.get() {
    return Ok(client);
  }
  let client = reqwest::Client::builder()
    .timeout(Duration::from_secs(10))
    .redirect(reqwest::redirect::Policy::none())
    .build()?;
  Ok(CLIENT.get_or_init(|| client))
}

/// Keeps OAuth transport and decoding errors out of logs because they may contain credentials.
fn oauth_error(_error: reqwest::Error) -> ApiError {
  ApiError::upstream("Discord OAuth request failed")
}

#[cfg(test)]
impl DiscordAccess {
  /// Changes how long REST members are reused, so tests can force a fresh fetch.
  const fn set_member_ttl(&mut self, ttl: Duration) {
    self.member_ttl = ttl;
  }

  /// Changes how long token identities are reused, so tests can force a fresh lookup.
  const fn set_identity_ttl(&mut self, ttl: Duration) {
    self.identity_ttl = ttl;
  }
}

#[cfg(test)]
mod tests;

impl std::fmt::Debug for OAuthClient {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("OAuthClient")
      .field("application_id", &self.application_id)
      .finish_non_exhaustive()
  }
}

impl std::fmt::Debug for DiscordAccess {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("DiscordAccess")
      .field("application_id", &self.application_id)
      .finish_non_exhaustive()
  }
}
