//! Discord `OAuth2` PKCE authentication and secure token storage.

use std::{
  fmt, fs,
  path::{Path, PathBuf},
  sync::Mutex,
  time::{Duration, SystemTime, UNIX_EPOCH},
};

use anyhow::{Context as _, Result, bail, ensure};
use base64::{Engine as _, engine::general_purpose::URL_SAFE_NO_PAD};
use reqwest::{Client, redirect::Policy};
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use tokio::{
  io::{AsyncReadExt as _, AsyncWriteExt as _},
  net::TcpListener,
  sync::watch,
  time::timeout,
};
use url::Url;
use zeroize::Zeroizing;

use crate::config::{DEFAULT_REDIRECT_PATH, write_private_atomic};

/// Only Discord `OAuth2` scope requested by `botge-tui`.
pub const OAUTH_SCOPE: &str = "identify";
/// Default keyring service name shared across deployments.
pub const KEYRING_SERVICE: &str = "org.mrewyorg.botge-tui";
/// Discord `OAuth2` authorization page URL.
pub const DISCORD_LOGIN_ENDPOINT: &str = "https://discord.com/oauth2/authorize";
/// Discord `OAuth2` token endpoint URL.
pub const DISCORD_EXCHANGE_ENDPOINT: &str = "https://discord.com/api/v10/oauth2/token";
/// Discord `OAuth2` token revocation URL.
pub const DISCORD_REVOKE_ENDPOINT: &str = "https://discord.com/api/v10/oauth2/token/revoke";
/// Default early-renewal margin before access token expiration (seconds).
pub const TOKEN_REFRESH_MARGIN_SECS: u64 = 30;
/// Maximum response body accepted from Discord token endpoints (64 KiB).
const MAX_OAUTH_BODY_BYTES: usize = 64 * 1024;
/// Maximum HTTP request head read from the local loopback callback socket (16 KiB).
const MAX_CALLBACK_REQUEST_BYTES: usize = 16 * 1024;
/// Request timeout applied to Discord `OAuth2` HTTP calls.
const OAUTH_TIMEOUT: Duration = Duration::from_secs(20);
/// Default fallback token filename inside the config directory.
pub const FALLBACK_TOKEN_FILE: &str = "tokens.json";
/// Maximum age allowed for OAuth token responses (`expires_in` sanity clamp, 1 year).
const MAX_EXPIRES_IN_SECS: u64 = 365 * 24 * 60 * 60;

/// Stored Discord `OAuth2` tokens with zeroized backing memory and redacted `Debug`.
#[derive(Clone)]
pub struct OAuthTokens {
  /// Bearer token sent to Botge's `/app/v1` API.
  pub access_token: Zeroizing<String>,
  /// Optional refresh token used to renew expired access tokens.
  pub refresh_token: Option<Zeroizing<String>>,
  /// Unix timestamp (seconds) when `access_token` expires.
  pub expires_at: u64,
  /// Space-separated granted scopes.
  pub scope: String,
}

impl OAuthTokens {
  /// Constructs an ephemeral token wrapper with no refresh token and a far-future expiry.
  #[must_use]
  pub fn ephemeral(access_token: impl Into<String>) -> Self {
    Self {
      access_token: Zeroizing::new(access_token.into()),
      refresh_token: None,
      expires_at: u64::MAX,
      scope: OAUTH_SCOPE.to_owned(),
    }
  }

  /// Returns `true` if the token is expired or within `margin_secs` of expiring.
  #[must_use]
  pub const fn is_expiring(&self, now_secs: u64, margin_secs: u64) -> bool {
    self.expires_at.saturating_sub(now_secs) <= margin_secs
  }

  /// Returns the current Unix timestamp in seconds.
  ///
  /// # Errors
  ///
  /// Returns an error if the host clock is earlier than the Unix epoch.
  pub fn unix_now() -> Result<u64> {
    Ok(
      SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .context("System clock precedes Unix epoch")?
        .as_secs(),
    )
  }
}

impl fmt::Debug for OAuthTokens {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("OAuthTokens")
      .field("access_token", &"[REDACTED]")
      .field(
        "refresh_token",
        &self.refresh_token.as_ref().map(|_tok| "[REDACTED]"),
      )
      .field("expires_at", &self.expires_at)
      .field("scope", &self.scope)
      .finish()
  }
}

/// On-disk JSON shape for persisted `OAuthTokens`.
#[derive(Deserialize, Serialize)]
struct StoredTokens {
  /// Bearer access token.
  access_token: String,
  /// Optional refresh token.
  refresh_token: Option<String>,
  /// Expiration time in Unix seconds.
  expires_at: u64,
  /// Granted OAuth scopes.
  scope: String,
}

impl OAuthTokens {
  /// Serializes the tokens to JSON for storage in the keyring or `0600` fallback file.
  ///
  /// # Errors
  ///
  /// Returns an error if serialization fails.
  fn to_json(&self) -> Result<Zeroizing<String>> {
    let payload = StoredTokens {
      access_token: self.access_token.to_string(),
      refresh_token: self.refresh_token.as_ref().map(|tok| tok.to_string()),
      expires_at: self.expires_at,
      scope: self.scope.clone(),
    };
    let json = serde_json::to_string(&payload).context("Failed to serialize OAuth tokens")?;
    Ok(Zeroizing::new(json))
  }

  /// Deserializes tokens from JSON previously written by [`Self::to_json`].
  ///
  /// # Errors
  ///
  /// Returns an error if the JSON is malformed or missing a non-empty access token.
  fn from_json(raw: &str) -> Result<Self> {
    let payload: StoredTokens =
      serde_json::from_str(raw).context("Stored OAuth token payload is malformed")?;
    ensure!(
      !payload.access_token.is_empty(),
      "Stored OAuth token payload has an empty access token."
    );
    Ok(Self {
      access_token: Zeroizing::new(payload.access_token),
      refresh_token: payload.refresh_token.map(Zeroizing::new),
      expires_at: payload.expires_at,
      scope: payload.scope,
    })
  }
}

/// Failure category returned by [`TokenStore`] operations.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StoreError {
  /// The OS keyring backend is unavailable in this environment (triggers file fallback).
  Unavailable(String),
  /// A storage read, write, permission, or parse error occurred.
  Failed(String),
}

impl fmt::Display for StoreError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::Unavailable(msg) | Self::Failed(msg) => f.write_str(msg),
    }
  }
}

impl std::error::Error for StoreError {}

/// Storage abstraction for Discord `OAuth2` tokens.
pub trait TokenStore: fmt::Debug + Send + Sync {
  /// Human-readable name of the active store backend.
  fn backend_name(&self) -> &str;

  /// Loads stored tokens if present.
  ///
  /// # Errors
  ///
  /// Returns [`StoreError`] if the backend is unavailable or the payload is invalid.
  fn load(&self) -> Result<Option<OAuthTokens>, StoreError>;

  /// Saves tokens, replacing any previous entry.
  ///
  /// # Errors
  ///
  /// Returns [`StoreError`] if the backend is unavailable or cannot persist the tokens.
  fn save(&self, tokens: &OAuthTokens) -> Result<(), StoreError>;

  /// Removes stored tokens if present.
  ///
  /// # Errors
  ///
  /// Returns [`StoreError`] if the backend is unavailable or deletion fails.
  fn clear(&self) -> Result<(), StoreError>;
}

/// Abstraction over a platform keyring entry so `KeyringTokenStore` is unit-testable.
pub(crate) trait KeyringBackend: fmt::Debug + Send + Sync {
  /// Reads the stored secret string from the keyring backend.
  ///
  /// # Errors
  ///
  /// Returns [`keyring::Error`] when no entry exists or access fails.
  fn get_password(&self) -> Result<String, keyring::Error>;

  /// Stores the secret string in the keyring backend.
  ///
  /// # Errors
  ///
  /// Returns [`keyring::Error`] when access fails or writing is denied.
  fn set_password(&self, secret: &str) -> Result<(), keyring::Error>;

  /// Deletes the stored entry from the keyring backend.
  ///
  /// # Errors
  ///
  /// Returns [`keyring::Error`] when access fails or deletion is denied.
  fn delete_credential(&self) -> Result<(), keyring::Error>;
}

/// Real OS keyring backend wrapping `keyring::Entry` on a dedicated thread to avoid Tokio deadlocks.
#[derive(Debug)]
struct SystemKeyringBackend {
  /// Keyring service name.
  service: String,
  /// Deployment-scoped keyring account identifier.
  account: String,
}

/// Operation dispatched through [`SystemKeyringBackend`].
enum KeyringOp {
  /// Read the stored secret string.
  Get,
  /// Write a secret string.
  Set(Zeroizing<String>),
  /// Delete the stored entry.
  Delete,
}

/// Runs a blocking keyring operation on a fresh OS thread so Linux `async-secret-service` never
/// deadlocks a Tokio worker thread.
///
/// # Errors
///
/// Returns [`keyring::Error`] when the worker thread panics or `op` fails.
fn run_on_keyring_thread<T: Send + 'static>(
  op: impl FnOnce() -> Result<T, keyring::Error> + Send + 'static,
) -> Result<T, keyring::Error> {
  std::thread::spawn(op)
    .join()
    .map_err(|_panic| keyring::Error::Invalid("keyring".to_owned(), "thread panicked".to_owned()))?
}

/// Applies `op` to the real platform keyring entry (executed off Tokio worker threads).
///
/// # Errors
///
/// Returns [`keyring::Error`] if entry creation or the operation fails.
fn execute_keyring_op(
  service: &str,
  account: &str,
  op: KeyringOp,
) -> Result<Option<String>, keyring::Error> {
  let entry = keyring::Entry::new(service, account)?;
  match op {
    KeyringOp::Get => entry.get_password().map(Some),
    KeyringOp::Set(secret) => entry.set_password(&secret).map(|()| None),
    KeyringOp::Delete => entry.delete_credential().map(|()| None),
  }
}

impl KeyringBackend for SystemKeyringBackend {
  fn get_password(&self) -> Result<String, keyring::Error> {
    let (service, account) = (self.service.clone(), self.account.clone());
    run_on_keyring_thread(move || execute_keyring_op(&service, &account, KeyringOp::Get))?
      .ok_or(keyring::Error::NoEntry)
  }

  fn set_password(&self, secret: &str) -> Result<(), keyring::Error> {
    let (service, account) = (self.service.clone(), self.account.clone());
    let secret = Zeroizing::new(secret.to_owned());
    run_on_keyring_thread(move || execute_keyring_op(&service, &account, KeyringOp::Set(secret)))
      .map(|_| ())
  }

  fn delete_credential(&self) -> Result<(), keyring::Error> {
    let (service, account) = (self.service.clone(), self.account.clone());
    run_on_keyring_thread(move || execute_keyring_op(&service, &account, KeyringOp::Delete))
      .map(|_| ())
  }
}

/// OS keyring backend (`Keychain`, `Secret Service` via `zbus`, or Windows Credential Manager).
#[derive(Debug)]
pub struct KeyringTokenStore {
  /// Underlying platform or mock keyring backend.
  backend: Box<dyn KeyringBackend>,
}

impl KeyringTokenStore {
  /// Creates a new keyring store for the given account identifier.
  #[must_use]
  pub fn new(account: impl Into<String>) -> Self {
    Self {
      backend: Box::new(SystemKeyringBackend {
        service: KEYRING_SERVICE.to_owned(),
        account: account.into(),
      }),
    }
  }

  /// Creates a keyring store backed by a custom implementation (used by tests).
  #[cfg(test)]
  pub(crate) fn with_backend(backend: Box<dyn KeyringBackend>) -> Self {
    Self { backend }
  }
}

impl TokenStore for KeyringTokenStore {
  fn backend_name(&self) -> &'static str {
    "OS keyring"
  }

  fn load(&self) -> Result<Option<OAuthTokens>, StoreError> {
    match self.backend.get_password() {
      Ok(raw) => {
        let raw = Zeroizing::new(raw);
        OAuthTokens::from_json(&raw)
          .map(Some)
          .map_err(|err| StoreError::Failed(err.to_string()))
      }
      Err(keyring::Error::NoEntry) => Ok(None),
      Err(keyring::Error::NoStorageAccess(err)) => Err(StoreError::Unavailable(format!(
        "OS keyring access unavailable: {err}"
      ))),
      Err(err) => Err(StoreError::Unavailable(format!(
        "OS keyring read failed: {err}"
      ))),
    }
  }

  fn save(&self, tokens: &OAuthTokens) -> Result<(), StoreError> {
    let json = tokens
      .to_json()
      .map_err(|err| StoreError::Failed(err.to_string()))?;
    self
      .backend
      .set_password(&json)
      .map_err(|err| StoreError::Unavailable(format!("OS keyring write failed: {err}")))
  }

  fn clear(&self) -> Result<(), StoreError> {
    match self.backend.delete_credential() {
      Ok(()) | Err(keyring::Error::NoEntry) => Ok(()),
      Err(err) => Err(StoreError::Unavailable(format!(
        "OS keyring delete failed: {err}"
      ))),
    }
  }
}

/// Owner-only (`0600`) JSON token file used as fallback on headless Linux/SSH systems.
#[derive(Debug)]
pub struct FileTokenStore {
  /// Path to `tokens.json`.
  path: PathBuf,
}

impl FileTokenStore {
  /// Creates a file store rooted at `path`.
  #[must_use]
  pub fn new(path: impl Into<PathBuf>) -> Self {
    Self { path: path.into() }
  }

  /// Returns the backing file path.
  #[must_use]
  pub fn path(&self) -> &Path {
    &self.path
  }

  /// Converts a displayable error into [`StoreError::Failed`].
  fn fail(err: impl fmt::Display) -> StoreError {
    StoreError::Failed(err.to_string())
  }

  /// Ensures existing token files on Unix are not readable by group or others.
  ///
  /// # Errors
  ///
  /// Returns [`StoreError::Failed`] when metadata cannot be read or permissions are too wide.
  fn check_permissions(&self) -> Result<(), StoreError> {
    #[cfg(unix)]
    {
      use std::os::unix::fs::PermissionsExt as _;
      let meta = fs::metadata(&self.path).map_err(Self::fail)?;
      let mode = meta.permissions().mode() & 0o777;
      if mode & 0o077 != 0 {
        return Err(StoreError::Failed(format!(
          "Token file {} has insecure permissions ({mode:o}); run `chmod 600`.",
          self.path.display()
        )));
      }
    };
    Ok(())
  }
}

impl TokenStore for FileTokenStore {
  fn backend_name(&self) -> &'static str {
    "token file (0600)"
  }

  fn load(&self) -> Result<Option<OAuthTokens>, StoreError> {
    if !self.path.exists() {
      return Ok(None);
    }
    self.check_permissions()?;
    let raw = fs::read_to_string(&self.path)
      .map(Zeroizing::new)
      .map_err(Self::fail)?;
    OAuthTokens::from_json(&raw).map(Some).map_err(Self::fail)
  }

  fn save(&self, tokens: &OAuthTokens) -> Result<(), StoreError> {
    let json = tokens.to_json().map_err(Self::fail)?;
    write_private_atomic(&self.path, json.as_bytes()).map_err(Self::fail)
  }

  fn clear(&self) -> Result<(), StoreError> {
    match fs::remove_file(&self.path) {
      Ok(()) => Ok(()),
      Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(()),
      Err(err) => Err(Self::fail(err)),
    }
  }
}

/// Tries a primary store (OS keyring) and falls back to [`FileTokenStore`] when unavailable.
#[derive(Debug)]
pub struct FallbackTokenStore {
  /// Primary credential store (normally OS keyring).
  primary: Box<dyn TokenStore>,
  /// Fallback `0600` file store.
  fallback: FileTokenStore,
  /// Non-secret note describing whether fallback was engaged.
  note: Mutex<Option<String>>,
}

impl FallbackTokenStore {
  /// Creates a fallback wrapper around `primary` and `fallback`.
  #[must_use]
  pub fn new(primary: Box<dyn TokenStore>, fallback: FileTokenStore) -> Self {
    Self {
      primary,
      fallback,
      note: Mutex::new(None),
    }
  }

  /// Returns a non-secret status message when the fallback file store was used.
  #[must_use]
  pub fn fallback_note(&self) -> Option<String> {
    self
      .note
      .lock()
      .unwrap_or_else(std::sync::PoisonError::into_inner)
      .clone()
  }

  /// Records that the fallback file store handled the operation.
  fn record_fallback(&self, reason: &str) {
    let mut note = self
      .note
      .lock()
      .unwrap_or_else(std::sync::PoisonError::into_inner);
    *note = Some(format!(
      "Using {} fallback ({reason}).",
      self.fallback.path().display()
    ));
  }
}

impl TokenStore for FallbackTokenStore {
  fn backend_name(&self) -> &str {
    if self.fallback_note().is_some() {
      self.fallback.backend_name()
    } else {
      self.primary.backend_name()
    }
  }

  fn load(&self) -> Result<Option<OAuthTokens>, StoreError> {
    match self.primary.load() {
      Ok(Some(tokens)) => Ok(Some(tokens)),
      Ok(None) => self.fallback.load(),
      Err(StoreError::Unavailable(reason)) => {
        self.record_fallback(&reason);
        self.fallback.load()
      }
      Err(err) => Err(err),
    }
  }

  fn save(&self, tokens: &OAuthTokens) -> Result<(), StoreError> {
    match self.primary.save(tokens) {
      Ok(()) => {
        drop(self.fallback.clear());
        Ok(())
      }
      Err(StoreError::Unavailable(reason)) => {
        self.record_fallback(&reason);
        self.fallback.save(tokens)
      }
      Err(err) => Err(err),
    }
  }

  fn clear(&self) -> Result<(), StoreError> {
    let primary_res = self.primary.clear();
    let fallback_res = self.fallback.clear();
    match (primary_res, fallback_res) {
      (Ok(()) | Err(StoreError::Unavailable(_)), Ok(())) => Ok(()),
      (Err(err), _) | (_, Err(err)) => Err(err),
    }
  }
}

/// In-memory token store used for `--token` overrides and unit tests.
#[derive(Debug, Default)]
pub struct MemoryTokenStore {
  /// Stored token slot.
  slot: Mutex<Option<OAuthTokens>>,
}

impl MemoryTokenStore {
  /// Creates an in-memory store optionally seeded with `tokens`.
  #[must_use]
  pub const fn new(tokens: Option<OAuthTokens>) -> Self {
    Self {
      slot: Mutex::new(tokens),
    }
  }
}

impl TokenStore for MemoryTokenStore {
  fn backend_name(&self) -> &'static str {
    "in-memory override"
  }

  fn load(&self) -> Result<Option<OAuthTokens>, StoreError> {
    Ok(
      self
        .slot
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .clone(),
    )
  }

  fn save(&self, tokens: &OAuthTokens) -> Result<(), StoreError> {
    let mut guard = self
      .slot
      .lock()
      .unwrap_or_else(std::sync::PoisonError::into_inner);
    *guard = Some(tokens.clone());
    drop(guard);
    Ok(())
  }

  fn clear(&self) -> Result<(), StoreError> {
    let mut guard = self
      .slot
      .lock()
      .unwrap_or_else(std::sync::PoisonError::into_inner);
    *guard = None;
    drop(guard);
    Ok(())
  }
}

/// PKCE S256 verifier/challenge pair and random OAuth `state` value.
#[derive(Clone)]
pub struct PkcePair {
  /// High-entropy secret code verifier.
  verifier: Zeroizing<String>,
  /// Base64url SHA-256 challenge sent in the authorization URL.
  challenge: String,
  /// Random state echoed by Discord in the callback redirect.
  state: String,
}

impl fmt::Debug for PkcePair {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("PkcePair")
      .field("verifier", &"[REDACTED]")
      .field("challenge", &self.challenge)
      .field("state", &"[REDACTED]")
      .finish()
  }
}

impl PkcePair {
  /// Generates a fresh cryptographically random PKCE pair and state token.
  ///
  /// # Errors
  ///
  /// Returns an error if the OS CSPRNG fails.
  pub fn generate() -> Result<Self> {
    let mut verifier_bytes = [0_u8; 32];
    let mut state_bytes = [0_u8; 16];
    getrandom::fill(&mut verifier_bytes).map_err(|err| anyhow::anyhow!("CSPRNG failed: {err}"))?;
    getrandom::fill(&mut state_bytes).map_err(|err| anyhow::anyhow!("CSPRNG failed: {err}"))?;
    let verifier = Zeroizing::new(URL_SAFE_NO_PAD.encode(verifier_bytes));
    let state = URL_SAFE_NO_PAD.encode(state_bytes);
    let challenge = s256_challenge(&verifier);
    Ok(Self {
      verifier,
      challenge,
      state,
    })
  }

  /// Returns the S256 challenge string.
  #[must_use]
  pub fn challenge(&self) -> &str {
    &self.challenge
  }

  /// Returns the expected OAuth `state` parameter.
  #[must_use]
  pub fn state(&self) -> &str {
    &self.state
  }

  /// Returns the secret verifier sent during code exchange.
  #[must_use]
  pub fn verifier(&self) -> &str {
    &self.verifier
  }
}

/// Computes the RFC 7636 S256 challenge for `verifier`.
fn s256_challenge(verifier: &str) -> String {
  let digest = Sha256::digest(verifier.as_bytes());
  URL_SAFE_NO_PAD.encode(digest)
}

/// Constant-time equality check for OAuth `state` strings.
fn fixed_time_eq(left: &str, right: &str) -> bool {
  let left_bytes = left.as_bytes();
  let right_bytes = right.as_bytes();
  if left_bytes.len() != right_bytes.len() {
    return false;
  }
  let mut diff = 0_u8;
  for (a, b) in left_bytes.iter().zip(right_bytes.iter()) {
    diff |= a ^ b;
  }
  diff == 0
}

/// Raw token JSON returned by Discord's `/oauth2/token` endpoint.
#[derive(Deserialize)]
struct TokenEndpointResponse {
  /// Issued access token.
  access_token: String,
  /// Optional refresh token.
  refresh_token: Option<String>,
  /// Lifetime in seconds.
  expires_in: u64,
  /// Granted scopes string.
  #[serde(default)]
  scope: String,
}

/// Discord `OAuth2` public-client helper supporting PKCE exchange, refresh, and revoke.
#[derive(Clone, Debug)]
pub struct DiscordOAuth {
  /// Discord application ID.
  application_id: String,
  /// Authorization page endpoint.
  login_endpoint: Url,
  /// Token exchange/refresh endpoint.
  exchange_endpoint: Url,
  /// Token revocation endpoint.
  revoke_endpoint: Url,
  /// Bounded HTTP client (no redirects, 20 s timeout).
  http: Client,
}

impl DiscordOAuth {
  /// Creates a client targeting Discord's production `OAuth2` endpoints.
  ///
  /// # Errors
  ///
  /// Returns an error if the HTTP client cannot be constructed.
  pub fn new(application_id: impl Into<String>) -> Result<Self> {
    let login_endpoint = Url::parse(DISCORD_LOGIN_ENDPOINT).context("Invalid authorize URL")?;
    let exchange_endpoint = Url::parse(DISCORD_EXCHANGE_ENDPOINT).context("Invalid token URL")?;
    let revoke_endpoint = Url::parse(DISCORD_REVOKE_ENDPOINT).context("Invalid revoke URL")?;
    Self::with_endpoints(
      application_id,
      login_endpoint,
      exchange_endpoint,
      revoke_endpoint,
    )
  }

  /// Creates a client with explicit endpoints (used by loopback integration tests).
  ///
  /// # Errors
  ///
  /// Returns an error if the HTTP client cannot be constructed.
  pub fn with_endpoints(
    application_id: impl Into<String>,
    login_endpoint: Url,
    exchange_endpoint: Url,
    revoke_endpoint: Url,
  ) -> Result<Self> {
    let http = Client::builder()
      .redirect(Policy::none())
      .timeout(OAUTH_TIMEOUT)
      .user_agent(concat!("botge-tui/", env!("CARGO_PKG_VERSION")))
      .build()
      .context("Failed to build OAuth HTTP client")?;
    Ok(Self {
      application_id: application_id.into(),
      login_endpoint,
      exchange_endpoint,
      revoke_endpoint,
      http,
    })
  }

  /// Builds the authorization URL to open in the user's browser.
  #[must_use]
  pub fn authorization_url(&self, redirect_uri: &Url, pkce: &PkcePair) -> Url {
    let mut url = self.login_endpoint.clone();
    url
      .query_pairs_mut()
      .append_pair("response_type", "code")
      .append_pair("client_id", &self.application_id)
      .append_pair("scope", OAUTH_SCOPE)
      .append_pair("redirect_uri", redirect_uri.as_str())
      .append_pair("code_challenge", pkce.challenge())
      .append_pair("code_challenge_method", "S256")
      .append_pair("state", pkce.state());
    url
  }

  /// Exchanges an authorization code for Discord `OAuth2` tokens.
  ///
  /// # Errors
  ///
  /// Returns an error on network failure, non-2xx status, oversized body, or invalid JSON.
  pub async fn exchange_code(
    &self,
    code: &str,
    redirect_uri: &Url,
    pkce: &PkcePair,
    now_secs: u64,
  ) -> Result<OAuthTokens> {
    let params = [
      ("client_id", self.application_id.as_str()),
      ("grant_type", "authorization_code"),
      ("code", code),
      ("redirect_uri", redirect_uri.as_str()),
      ("code_verifier", pkce.verifier()),
    ];
    self.request_tokens(&params, now_secs).await
  }

  /// Renews tokens using a refresh token.
  ///
  /// # Errors
  ///
  /// Returns an error if Discord rejects the refresh token or returns an invalid payload.
  pub async fn refresh_tokens(&self, refresh_token: &str, now_secs: u64) -> Result<OAuthTokens> {
    let params = [
      ("client_id", self.application_id.as_str()),
      ("grant_type", "refresh_token"),
      ("refresh_token", refresh_token),
    ];
    self.request_tokens(&params, now_secs).await
  }

  /// Best-effort token revocation during sign-out.
  ///
  /// # Errors
  ///
  /// Returns an error if the revocation request fails at the network layer.
  pub async fn revoke_token(&self, access_token: &str) -> Result<()> {
    let params = [
      ("client_id", self.application_id.as_str()),
      ("token", access_token),
      ("token_type_hint", "access_token"),
    ];
    let response = self
      .http
      .post(self.revoke_endpoint.clone())
      .form(&params)
      .send()
      .await
      .context("Failed to contact Discord revocation endpoint")?;
    ensure!(
      response.status().is_success() || response.status().as_u16() == 400,
      "Discord revocation endpoint returned HTTP {}.",
      response.status()
    );
    Ok(())
  }

  /// Sends a bounded form POST to the token endpoint and decodes [`OAuthTokens`].
  ///
  /// # Errors
  ///
  /// Returns an error on network failure, non-success HTTP status, oversized body, or invalid JSON.
  async fn request_tokens(&self, params: &[(&str, &str)], now_secs: u64) -> Result<OAuthTokens> {
    let mut response = self
      .http
      .post(self.exchange_endpoint.clone())
      .form(params)
      .send()
      .await
      .context("Failed to reach Discord OAuth token endpoint")?;
    let status = response.status();
    let mut body = Vec::new();
    while let Some(chunk) = response
      .chunk()
      .await
      .context("Failed reading Discord OAuth response")?
    {
      ensure!(
        body.len().saturating_add(chunk.len()) <= MAX_OAUTH_BODY_BYTES,
        "Discord OAuth response exceeded size limit."
      );
      body.extend_from_slice(&chunk);
    }
    if status.as_u16() == 429 {
      bail!("Discord rate-limited the login request. Try again shortly.");
    }
    if status.is_client_error() {
      bail!("Discord rejected the login request (HTTP {status}).");
    }
    if !status.is_success() {
      bail!("Discord OAuth service is unavailable (HTTP {status}).");
    }
    let body_text = Zeroizing::new(
      String::from_utf8(body).context("Discord OAuth response was not valid UTF-8")?,
    );
    parse_token_response(&body_text, now_secs)
  }
}

/// Parses a Discord token endpoint JSON response into [`OAuthTokens`].
///
/// # Errors
///
/// Returns an error if the JSON is malformed or `access_token` is blank.
pub fn parse_token_response(raw: &str, now_secs: u64) -> Result<OAuthTokens> {
  let parsed: TokenEndpointResponse =
    serde_json::from_str(raw).context("Malformed Discord OAuth token response")?;
  ensure!(
    !parsed.access_token.trim().is_empty(),
    "Discord OAuth token response omitted access_token."
  );
  let lifetime = parsed.expires_in.min(MAX_EXPIRES_IN_SECS);
  Ok(OAuthTokens {
    access_token: Zeroizing::new(parsed.access_token),
    refresh_token: parsed.refresh_token.map(Zeroizing::new),
    expires_at: now_secs.saturating_add(lifetime),
    scope: if parsed.scope.is_empty() {
      OAUTH_SCOPE.to_owned()
    } else {
      parsed.scope
    },
  })
}

/// Validates a loopback callback URL and extracts the authorization `code`.
///
/// # Errors
///
/// Returns an error on mismatched redirect URI, state mismatch, Discord error response, or
/// missing authorization code.
pub fn parse_callback_url(
  callback: &Url,
  expected_redirect: &Url,
  expected_state: &str,
) -> Result<String> {
  ensure!(
    callback.scheme() == expected_redirect.scheme()
      && callback.host_str() == expected_redirect.host_str()
      && callback.port_or_known_default() == expected_redirect.port_or_known_default()
      && callback.path() == expected_redirect.path(),
    "Callback URL does not match the registered redirect URI."
  );
  let mut state = None;
  let mut code = None;
  let mut error = None;
  for (key, value) in callback.query_pairs() {
    match key.as_ref() {
      "state" => state = Some(value.into_owned()),
      "code" => code = Some(value.into_owned()),
      "error" => error = Some(value.into_owned()),
      _ => {}
    }
  }
  let received_state = state.context("OAuth callback omitted state.")?;
  ensure!(
    fixed_time_eq(&received_state, expected_state),
    "OAuth callback state mismatch."
  );
  if let Some(err) = error {
    bail!("Discord authorization denied: {err}");
  }
  let code = code.context("OAuth callback omitted code.")?;
  ensure!(
    !code.trim().is_empty(),
    "OAuth callback returned an empty code."
  );
  Ok(code)
}

/// Builds the loopback redirect URI for a bound port.
///
/// # Errors
///
/// Returns an error if URL parsing fails.
pub fn loopback_redirect_uri(port: u16) -> Result<Url> {
  Url::parse(&format!("http://127.0.0.1:{port}{DEFAULT_REDIRECT_PATH}"))
    .context("Invalid loopback redirect URI")
}

/// Binds a loopback listener for Discord's redirect callback (`port` or ephemeral `0`).
///
/// # Errors
///
/// Returns an error if the socket cannot bind on `127.0.0.1`.
pub async fn bind_loopback_listener(port: Option<u16>) -> Result<(TcpListener, Url)> {
  let listener = TcpListener::bind(("127.0.0.1", port.unwrap_or(0)))
    .await
    .context("Failed to bind loopback OAuth callback listener")?;
  let bound_port = listener
    .local_addr()
    .context("Failed to inspect callback listener address")?
    .port();
  let redirect_uri = loopback_redirect_uri(bound_port)?;
  Ok((listener, redirect_uri))
}

/// Waits for a single HTTP callback request on `listener` and returns the authorization `code`.
///
/// # Errors
///
/// Returns an error if cancelled, timed out, or the received callback request is invalid.
pub async fn await_loopback_callback(
  listener: TcpListener,
  expected_redirect: &Url,
  expected_state: &str,
  wait_limit: Duration,
  mut cancel: watch::Receiver<bool>,
) -> Result<String> {
  let accepted = timeout(wait_limit, async {
    tokio::select! {
      res = listener.accept() => res.map(Some).context("Callback accept failed"),
      _ = cancel.changed() => Ok(None),
    }
  })
  .await
  .context("Timed out waiting for Discord OAuth callback.")??;
  let Some((mut stream, _peer)) = accepted else {
    bail!("Discord sign-in was cancelled.");
  };
  let mut buf = vec![0_u8; MAX_CALLBACK_REQUEST_BYTES];
  let read = stream
    .read(&mut buf)
    .await
    .context("Failed reading callback HTTP request")?;
  buf.truncate(read);
  let request = std::str::from_utf8(&buf).context("Callback HTTP request was not UTF-8")?;
  let target = request
    .lines()
    .next()
    .and_then(|line| line.split_whitespace().nth(1))
    .context("Malformed HTTP callback request line")?;
  let origin = format!(
    "{}://{}:{}",
    expected_redirect.scheme(),
    expected_redirect.host_str().unwrap_or("127.0.0.1"),
    expected_redirect.port().unwrap_or(80)
  );
  let callback_url =
    Url::parse(&format!("{origin}{target}")).context("Invalid callback request target")?;
  let result = parse_callback_url(&callback_url, expected_redirect, expected_state);
  let (status, body) = if result.is_ok() {
    (
      "200 OK",
      "<!doctype html><title>Botge TUI</title><p>Sign-in complete. You can close this tab.</p>",
    )
  } else {
    (
      "400 Bad Request",
      "<!doctype html><title>Botge TUI</title><p>Sign-in failed. Return to your terminal.</p>",
    )
  };
  let reply = format!(
    "HTTP/1.1 {status}\r\nContent-Type: text/html; charset=utf-8\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
    body.len()
  );
  drop(stream.write_all(reply.as_bytes()).await);
  drop(stream.shutdown().await);
  result
}

/// Attempts to open `url` in the system browser.
///
/// # Errors
///
/// Returns an error if the operating system cannot launch a browser handler.
pub fn open_browser(url: &Url) -> Result<()> {
  open::that_detached(url.as_str()).context("Failed to open the system browser")
}

#[cfg(test)]
mod tests;
