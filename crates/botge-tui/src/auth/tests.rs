//! Unit and loopback integration tests for `botge_tui::auth`.
#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  clippy::assertions_on_result_states,
  reason = "auth tests assert errors, redacted output, and loopback callbacks directly"
)]

use std::{fs, time::Duration};

use anyhow::Result;
use axum::{Router, http::StatusCode, routing::post};
use tempfile::tempdir;
use tokio::{io::AsyncWriteExt as _, net::TcpStream, sync::watch};
use url::Url;

use super::{
  DiscordOAuth, FallbackTokenStore, FileTokenStore, KeyringBackend, KeyringTokenStore,
  MemoryTokenStore, OAuthTokens, PkcePair, StoreError, TOKEN_REFRESH_MARGIN_SECS, TokenStore,
  await_loopback_callback, bind_loopback_listener, fixed_time_eq, loopback_redirect_uri,
  parse_callback_url, parse_token_response,
};

#[derive(Debug)]
struct MockKeyring {
  get_result: std::sync::Mutex<Result<String, keyring::Error>>,
  set_error: Option<fn() -> keyring::Error>,
  delete_error: Option<fn() -> keyring::Error>,
}

impl KeyringBackend for MockKeyring {
  fn get_password(&self) -> Result<String, keyring::Error> {
    let guard = self
      .get_result
      .lock()
      .unwrap_or_else(std::sync::PoisonError::into_inner);
    match &*guard {
      Ok(val) => Ok(val.clone()),
      Err(keyring::Error::NoEntry) => Err(keyring::Error::NoEntry),
      Err(keyring::Error::NoStorageAccess(_)) => Err(keyring::Error::NoStorageAccess(Box::new(
        std::io::Error::other("locked"),
      ))),
      Err(_) => Err(keyring::Error::Invalid("acct".to_owned(), "bad".to_owned())),
    }
  }

  fn set_password(&self, secret: &str) -> Result<(), keyring::Error> {
    if let Some(make_err) = self.set_error {
      return Err(make_err());
    }
    let mut guard = self
      .get_result
      .lock()
      .unwrap_or_else(std::sync::PoisonError::into_inner);
    *guard = Ok(secret.to_owned());
    drop(guard);
    Ok(())
  }

  fn delete_credential(&self) -> Result<(), keyring::Error> {
    if let Some(make_err) = self.delete_error {
      return Err(make_err());
    }
    let mut guard = self
      .get_result
      .lock()
      .unwrap_or_else(std::sync::PoisonError::into_inner);
    *guard = Err(keyring::Error::NoEntry);
    drop(guard);
    Ok(())
  }
}

#[derive(Debug)]
struct FailingStore;

impl TokenStore for FailingStore {
  fn backend_name(&self) -> &'static str {
    "failing"
  }

  fn load(&self) -> Result<Option<OAuthTokens>, StoreError> {
    Err(StoreError::Failed("boom".to_owned()))
  }

  fn save(&self, _tokens: &OAuthTokens) -> Result<(), StoreError> {
    Err(StoreError::Failed("boom".to_owned()))
  }

  fn clear(&self) -> Result<(), StoreError> {
    Err(StoreError::Failed("boom".to_owned()))
  }
}

#[derive(Debug)]
struct UnavailableStore;

impl TokenStore for UnavailableStore {
  fn backend_name(&self) -> &'static str {
    "unavailable"
  }

  fn load(&self) -> Result<Option<OAuthTokens>, StoreError> {
    Err(StoreError::Unavailable("no daemon".to_owned()))
  }

  fn save(&self, _tokens: &OAuthTokens) -> Result<(), StoreError> {
    Err(StoreError::Unavailable("no daemon".to_owned()))
  }

  fn clear(&self) -> Result<(), StoreError> {
    Err(StoreError::Unavailable("no daemon".to_owned()))
  }
}

#[test]
fn redacts_tokens_and_checks_expiry() -> Result<()> {
  let tokens = OAuthTokens {
    access_token: "super-secret-access".to_owned().into(),
    refresh_token: Some("super-secret-refresh".to_owned().into()),
    expires_at: 1_000,
    scope: "identify".to_owned(),
  };
  let debug = format!("{tokens:?}");
  assert!(!debug.contains("super-secret-access"));
  assert!(!debug.contains("super-secret-refresh"));
  assert!(debug.contains("[REDACTED]"));

  assert!(!tokens.is_expiring(900, TOKEN_REFRESH_MARGIN_SECS));
  assert!(tokens.is_expiring(970, TOKEN_REFRESH_MARGIN_SECS));
  assert!(tokens.is_expiring(1_200, TOKEN_REFRESH_MARGIN_SECS));
  assert!(OAuthTokens::unix_now()? > 1_600_000_000);

  let eph = OAuthTokens::ephemeral("tok");
  assert!(!eph.is_expiring(1_900_000_000, 30));

  let pkce = PkcePair::generate()?;
  assert_ne!(pkce.challenge(), "");
  assert_ne!(pkce.state(), "");
  assert_ne!(pkce.verifier(), "");
  let pkce_dbg = format!("{pkce:?}");
  assert!(!pkce_dbg.contains(pkce.verifier()));
  assert!(!pkce_dbg.contains(pkce.state()));
  assert!(fixed_time_eq("abc", "abc"));
  assert!(!fixed_time_eq("abc", "abd"));
  assert!(!fixed_time_eq("abc", "ab"));
  Ok(())
}

#[test]
fn persists_tokens_with_file_and_fallback_stores() -> Result<()> {
  let dir = tempdir()?;
  let path = dir.path().join("tokens.json");
  let file_store = FileTokenStore::new(&path);
  assert_eq!(file_store.backend_name(), "token file (0600)");
  assert_eq!(file_store.path(), path);
  assert!(file_store.load()?.is_none());

  let tokens = OAuthTokens {
    access_token: "acc-1".to_owned().into(),
    refresh_token: Some("ref-1".to_owned().into()),
    expires_at: 2_000,
    scope: "identify".to_owned(),
  };
  file_store.save(&tokens)?;
  let loaded = file_store
    .load()?
    .ok_or_else(|| anyhow::anyhow!("missing tokens"))?;
  assert_eq!(loaded.access_token.as_str(), "acc-1");
  assert_eq!(
    loaded.refresh_token.as_deref().map(String::as_str),
    Some("ref-1")
  );

  #[cfg(unix)]
  {
    use std::os::unix::fs::PermissionsExt as _;
    let mode = fs::metadata(&path)?.permissions().mode() & 0o777;
    assert_eq!(mode, 0o600);
    fs::set_permissions(&path, fs::Permissions::from_mode(0o644))?;
    assert!(file_store.load().is_err());
    fs::set_permissions(&path, fs::Permissions::from_mode(0o600))?
  };

  file_store.clear()?;
  file_store.clear()?;
  assert!(file_store.load()?.is_none());

  fs::write(
    &path,
    r#"{"access_token":"","refresh_token":null,"expires_at":1,"scope":"identify"}"#,
  )?;
  assert!(file_store.load().is_err());
  fs::write(&path, "not-json")?;
  assert!(file_store.load().is_err());
  file_store.clear()?;

  let fallback = FallbackTokenStore::new(Box::new(UnavailableStore), FileTokenStore::new(&path));
  assert_eq!(fallback.backend_name(), "unavailable");
  fallback.save(&tokens)?;
  assert!(fallback.fallback_note().is_some());
  assert_eq!(fallback.backend_name(), "token file (0600)");
  assert!(fallback.load()?.is_some());
  fallback.clear()?;
  assert!(fallback.load()?.is_none());

  assert_eq!(StoreError::Unavailable("x".to_owned()).to_string(), "x");
  assert_eq!(StoreError::Failed("y".to_owned()).to_string(), "y");

  let failing = FallbackTokenStore::new(Box::new(FailingStore), FileTokenStore::new(&path));
  assert!(matches!(failing.load(), Err(StoreError::Failed(_))));
  assert!(matches!(failing.save(&tokens), Err(StoreError::Failed(_))));
  assert!(matches!(failing.clear(), Err(StoreError::Failed(_))));

  let mem = MemoryTokenStore::new(None);
  let fallback_ok = FallbackTokenStore::new(Box::new(mem), FileTokenStore::new(&path));
  assert!(fallback_ok.load()?.is_none());
  fallback_ok.save(&tokens)?;
  assert!(fallback_ok.load()?.is_some());
  fallback_ok.clear()?;

  let direct_mem = MemoryTokenStore::new(Some(tokens.clone()));
  assert_eq!(direct_mem.backend_name(), "in-memory override");
  assert!(direct_mem.load()?.is_some());
  direct_mem.save(&tokens)?;
  direct_mem.clear()?;
  assert!(direct_mem.load()?.is_none());
  Ok(())
}

#[test]
fn parses_oauth_callbacks_and_token_responses() -> Result<()> {
  let redirect = loopback_redirect_uri(4317)?;
  let ok = Url::parse("http://127.0.0.1:4317/callback?state=st1&code=code123")?;
  assert_eq!(parse_callback_url(&ok, &redirect, "st1")?, "code123");

  let wrong_host = Url::parse("http://localhost:4317/callback?state=st1&code=code123")?;
  assert!(parse_callback_url(&wrong_host, &redirect, "st1").is_err());
  let wrong_state = Url::parse("http://127.0.0.1:4317/callback?state=bad&code=code123")?;
  assert!(parse_callback_url(&wrong_state, &redirect, "st1").is_err());
  let missing_state = Url::parse("http://127.0.0.1:4317/callback?code=code123")?;
  assert!(parse_callback_url(&missing_state, &redirect, "st1").is_err());
  let denied = Url::parse("http://127.0.0.1:4317/callback?state=st1&error=access_denied")?;
  assert!(parse_callback_url(&denied, &redirect, "st1").is_err());
  let missing_code = Url::parse("http://127.0.0.1:4317/callback?state=st1")?;
  assert!(parse_callback_url(&missing_code, &redirect, "st1").is_err());
  let empty = Url::parse("http://127.0.0.1:4317/callback?state=st1&code=%20")?;
  assert!(parse_callback_url(&empty, &redirect, "st1").is_err());

  let parsed = parse_token_response(
    r#"{"access_token":"a1","refresh_token":"r1","expires_in":604800}"#,
    100,
  )?;
  assert_eq!(parsed.access_token.as_str(), "a1");
  assert_eq!(parsed.expires_at, 604_900);
  assert_eq!(parsed.scope, "identify");
  assert!(parse_token_response(r#"{"access_token":" ","expires_in":10}"#, 100).is_err());
  assert!(parse_token_response("bad", 100).is_err());
  Ok(())
}

#[tokio::test]
async fn exchanges_refreshes_revokes_and_handles_loopback_callbacks() -> Result<()> {
  let app = Router::new()
    .route(
      "/token",
      post(|| async {
        (
          StatusCode::OK,
          r#"{"access_token":"acc-live","refresh_token":"ref-live","expires_in":3600,"scope":"identify"}"#,
        )
      }),
    )
    .route("/token-429", post(|| async { StatusCode::TOO_MANY_REQUESTS }))
    .route("/token-400", post(|| async { StatusCode::BAD_REQUEST }))
    .route("/token-500", post(|| async { StatusCode::INTERNAL_SERVER_ERROR }))
    .route("/revoke", post(|| async { StatusCode::OK }))
    .route("/revoke-400", post(|| async { StatusCode::BAD_REQUEST }))
    .route("/revoke-500", post(|| async { StatusCode::INTERNAL_SERVER_ERROR }));

  let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await?;
  let addr = listener.local_addr()?;
  let server = tokio::spawn(async move {
    drop(axum::serve(listener, app).await);
  });

  let base = format!("http://{addr}");
  let discord = DiscordOAuth::with_endpoints(
    "123456789012345678",
    Url::parse("https://discord.com/oauth2/authorize")?,
    Url::parse(&format!("{base}/token"))?,
    Url::parse(&format!("{base}/revoke"))?,
  )?;
  let redirect = loopback_redirect_uri(4317)?;
  let pkce = PkcePair::generate()?;
  let auth_url = discord.authorization_url(&redirect, &pkce);
  assert!(auth_url.as_str().contains("code_challenge_method=S256"));

  let tokens = discord
    .exchange_code("code-1", &redirect, &pkce, 500)
    .await?;
  assert_eq!(tokens.access_token.as_str(), "acc-live");
  assert_eq!(tokens.expires_at, 4_100);
  let renewed = discord.refresh_tokens("ref-live", 600).await?;
  assert_eq!(renewed.access_token.as_str(), "acc-live");
  discord.revoke_token("acc-live").await?;
  let revoke_400 = DiscordOAuth::with_endpoints(
    "123456789012345678",
    Url::parse("https://discord.com/oauth2/authorize")?,
    Url::parse(&format!("{base}/token"))?,
    Url::parse(&format!("{base}/revoke-400"))?,
  )?;
  revoke_400.revoke_token("acc-live").await?;
  let revoke_500 = DiscordOAuth::with_endpoints(
    "123456789012345678",
    Url::parse("https://discord.com/oauth2/authorize")?,
    Url::parse(&format!("{base}/token"))?,
    Url::parse(&format!("{base}/revoke-500"))?,
  )?;
  assert!(revoke_500.revoke_token("acc-live").await.is_err());

  for path in ["/token-429", "/token-400", "/token-500"] {
    let err_discord = DiscordOAuth::with_endpoints(
      "123456789012345678",
      Url::parse("https://discord.com/oauth2/authorize")?,
      Url::parse(&format!("{base}{path}"))?,
      Url::parse(&format!("{base}/revoke"))?,
    )?;
    assert!(err_discord.refresh_tokens("r", 0).await.is_err());
  }
  server.abort();
  Ok(())
}

#[tokio::test]
async fn handles_loopback_callbacks_and_cancel() -> Result<()> {
  let (cb_listener, cb_redirect) = bind_loopback_listener(None).await?;
  let port = cb_redirect
    .port()
    .ok_or_else(|| anyhow::anyhow!("missing port"))?;
  let (_tx, rx) = watch::channel(false);
  let sender = tokio::spawn(async move {
    let mut stream = TcpStream::connect(("127.0.0.1", port)).await?;
    stream
      .write_all(b"GET /callback?state=st-ok&code=cb-code HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n")
      .await?;
    Ok::<_, std::io::Error>(())
  });
  let code = await_loopback_callback(
    cb_listener,
    &cb_redirect,
    "st-ok",
    Duration::from_secs(5),
    rx,
  )
  .await?;
  sender.await??;
  assert_eq!(code, "cb-code");

  // Bad state yields HTTP 400 and error.
  let (bad_listener, bad_redirect) = bind_loopback_listener(None).await?;
  let bad_port = bad_redirect
    .port()
    .ok_or_else(|| anyhow::anyhow!("missing port"))?;
  let (_bad_tx, bad_rx) = watch::channel(false);
  let bad_sender = tokio::spawn(async move {
    let mut stream = TcpStream::connect(("127.0.0.1", bad_port)).await?;
    stream
      .write_all(b"GET /callback?state=wrong&code=cb-code HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n")
      .await?;
    Ok::<_, std::io::Error>(())
  });
  assert!(
    await_loopback_callback(
      bad_listener,
      &bad_redirect,
      "st-ok",
      Duration::from_secs(5),
      bad_rx,
    )
    .await
    .is_err()
  );
  bad_sender.await??;

  let (cancel_listener, cancel_redirect) = bind_loopback_listener(None).await?;
  let (cancel_tx, cancel_rx) = watch::channel(false);
  tokio::spawn(async move {
    let _sent = cancel_tx.send(true);
  });
  assert!(
    await_loopback_callback(
      cancel_listener,
      &cancel_redirect,
      "st",
      Duration::from_secs(5),
      cancel_rx,
    )
    .await
    .is_err()
  );

  assert!(DiscordOAuth::new("123456789012345678").is_ok());
  Ok(())
}

#[test]
fn exercises_keyring_token_store_branches() -> Result<()> {
  keyring::set_default_credential_builder(keyring::mock::default_credential_builder());
  let real = KeyringTokenStore::new("https://botge.example.com:123456789012345678");
  assert!(real.load()?.is_none());
  let sample = OAuthTokens {
    access_token: "sys-acc".to_owned().into(),
    refresh_token: Some("sys-ref".to_owned().into()),
    expires_at: 4_242,
    scope: "identify".to_owned(),
  };
  // `keyring::mock` returns an isolated credential per `Entry::new` call; round-trip is covered
  // by `MockKeyring` below. Calling all three ops verifies the dedicated-thread keyring dispatch.
  real.save(&sample)?;
  assert!(real.load()?.is_none());
  assert!(real.clear().is_ok());

  let store = KeyringTokenStore::with_backend(Box::new(MockKeyring {
    get_result: std::sync::Mutex::new(Err(keyring::Error::NoEntry)),
    set_error: None,
    delete_error: None,
  }));
  assert_eq!(store.backend_name(), "OS keyring");
  assert!(store.load()?.is_none());

  let tokens = OAuthTokens {
    access_token: "kr-acc".to_owned().into(),
    refresh_token: None,
    expires_at: 9_999,
    scope: "identify".to_owned(),
  };
  store.save(&tokens)?;
  let loaded = store
    .load()?
    .ok_or_else(|| anyhow::anyhow!("missing keyring tokens"))?;
  assert_eq!(loaded.access_token.as_str(), "kr-acc");
  store.clear()?;
  assert!(store.load()?.is_none());
  store.clear()?;

  let locked = KeyringTokenStore::with_backend(Box::new(MockKeyring {
    get_result: std::sync::Mutex::new(Err(keyring::Error::NoStorageAccess(Box::new(
      std::io::Error::other("locked"),
    )))),
    set_error: Some(|| keyring::Error::Invalid("acct".to_owned(), "denied".to_owned())),
    delete_error: Some(|| keyring::Error::Invalid("acct".to_owned(), "denied".to_owned())),
  }));
  assert!(matches!(locked.load(), Err(StoreError::Unavailable(_))));
  assert!(matches!(
    locked.save(&tokens),
    Err(StoreError::Unavailable(_))
  ));
  assert!(matches!(locked.clear(), Err(StoreError::Unavailable(_))));

  let other_err = KeyringTokenStore::with_backend(Box::new(MockKeyring {
    get_result: std::sync::Mutex::new(Err(keyring::Error::Invalid(
      "acct".to_owned(),
      "corrupt".to_owned(),
    ))),
    set_error: None,
    delete_error: None,
  }));
  assert!(matches!(other_err.load(), Err(StoreError::Unavailable(_))));

  let bad_json = KeyringTokenStore::with_backend(Box::new(MockKeyring {
    get_result: std::sync::Mutex::new(Ok("not-json".to_owned())),
    set_error: None,
    delete_error: None,
  }));
  assert!(matches!(bad_json.load(), Err(StoreError::Failed(_))));

  assert_eq!(super::run_on_keyring_thread(|| Ok(42)).ok(), Some(42));
  assert!(
    super::run_on_keyring_thread(|| -> Result<(), keyring::Error> { Err(keyring::Error::NoEntry) })
      .is_err()
  );
  Ok(())
}
