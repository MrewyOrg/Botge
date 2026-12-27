//! Shared loopback fixtures and tests that exercise the bot's service lifecycle.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Fixture failures and assertion panics describe test failures"
)]

use std::{assert_matches, collections::HashMap};

use axum::{
  Json, Router,
  http::StatusCode,
  routing::{get, patch, post, put},
};
use base64::{Engine as _, engine::general_purpose::STANDARD};
use botge_test_support::{TestServer, http_for, png_dimensions, png_pixel, user};
use ed25519_dalek::Signer as _;
use futures_util::{SinkExt as _, StreamExt as _};
use serde_json::{Value, json};
use tokio::sync::mpsc::{self, error::TryRecvError};
use tokio_tungstenite::{accept_async, tungstenite::Message};

use super::*;

mod benchmarks;

/// Wraps a gateway event with the sequence number expected by Serenity.
fn dispatch(event: &str, sequence: u64, data: &Value) -> Message {
  Message::Text(
    json!({"op":0, "t":event, "s":sequence, "d":data})
      .to_string()
      .into(),
  )
}

/// Simulates Discord's gateway handshake and forwards requested voice channels to the test.
#[expect(
  clippy::too_many_lines,
  reason = "Keep the sequential fixture setup, actions, and assertions in one scenario"
)]
async fn gateway(
  socket: tokio::net::TcpStream,
  url: &str,
  states: mpsc::UnboundedSender<Value>,
) -> Result<()> {
  let mut socket = accept_async(socket).await?;
  socket
    .send(Message::Text(
      r#"{"op":10,"d":{"heartbeat_interval":45000}}"#.into(),
    ))
    .await?;
  let mut sequence = 0;
  let mut joined = false;
  while let Some(message) = socket.next().await {
    let message = message?;
    if message.is_close() {
      break;
    }
    let Ok(payload) = serde_json::from_str::<Value>(message.to_text()?) else {
      continue;
    };
    match payload.get("op").and_then(Value::as_u64) {
      Some(2) => {
        sequence += 1;
        socket
          .send(dispatch(
            "READY",
            sequence,
            &json!({
                "v":10,"user":user("42"),"guilds":[{"id":"1","unavailable":false}],
                "session_id":"fixture","resume_gateway_url":url,"application":{"id":"42","flags":0}
            }),
          ))
          .await?;
        sequence += 1;
        socket
          .send(dispatch(
            "GUILD_CREATE",
            sequence,
            &botge_discord::test_support::gateway_guild("2", &["42"]),
          ))
          .await?;
        // A member leaving reaches the handler that forgets their REST record.
        sequence += 1;
        socket
          .send(dispatch(
            "GUILD_MEMBER_REMOVE",
            sequence,
            &json!({"guild_id":"1","user":user("3")}),
          ))
          .await?;
        sequence += 1;
        socket
          .send(dispatch("RESUMED", sequence, &json!({})))
          .await?;
        sequence += 1;
        socket.send(dispatch("INTERACTION_CREATE", sequence, &json!({
                    "type":2, "id":"9","application_id":"42","data":{"id":"7","name":"emote-shortcuts","type":1},
                    "guild_id":"1","channel_id":"42","token":"interaction","version":1,
                    "locale":"en-US","entitlements":[],"attachment_size_limit":10_485_760
                }))).await?;
        sequence += 1;
        socket.send(dispatch("INTERACTION_CREATE", sequence, &json!({
          "type":4,"id":"10","application_id":"42","data":{"id":"7","name":"emote-compose","type":1,"options":[]},
          "guild_id":"1","channel_id":"42","token":"autocomplete","version":1,
          "locale":"en-US","entitlements":[],"attachment_size_limit":10_485_760
        }))).await?;
        // Forward unknown button and modal submissions so every handler route reaches the commands.
        sequence += 1;
        socket.send(dispatch("INTERACTION_CREATE", sequence, &json!({
          "type":3,"id":"11","application_id":"42","data":{"custom_id":"unknown","component_type":2},
          "message":serenity::all::Message::default(),
          "guild_id":"1","channel_id":"42","token":"component","version":1,
          "locale":"en-US","entitlements":[],"attachment_size_limit":10_485_760
        }))).await?;
        sequence += 1;
        socket.send(dispatch("INTERACTION_CREATE", sequence, &json!({
          "type":5,"id":"12","application_id":"42","data":{"custom_id":"unknown","components":[]},
          "guild_id":"1","channel_id":"42","token":"modal","version":1,
          "locale":"en-US","entitlements":[],"attachment_size_limit":10_485_760
        }))).await?;
        let intents = payload
          .pointer("/d/intents")
          .and_then(Value::as_u64)
          .unwrap_or_default();
        assert_ne!(intents & GatewayIntents::MESSAGE_CONTENT.bits(), 0);
        // Exercise the bot-author and spaced-prefix filters before sending a valid shortcut.
        for (id, author, content) in [
          (10, "42", "+Wave"),
          (11, "3", "+ Wave"),
          (12, "3", "+Wave Wave:3"),
          (13, "3", "+Missing:5"),
        ] {
          let mut message = serde_json::to_value(serenity::all::Message::default())?;
          let fields = message.as_object_mut().context("missing message fields")?;
          fields.extend([
            ("id".into(), json!(id.to_string())),
            ("author".into(), user(author)),
            ("guild_id".into(), json!("1")),
            ("channel_id".into(), json!("42")),
            ("content".into(), json!(content)),
          ]);
          sequence += 1;
          socket
            .send(dispatch("MESSAGE_CREATE", sequence, &message))
            .await?;
        }
      }
      Some(4) => {
        let channel = payload
          .pointer("/d/channel_id")
          .cloned()
          .unwrap_or(Value::Null);
        if channel.is_null() && !joined {
          continue;
        }
        drop(states.send(channel.clone()));
        sequence += 1;
        socket.send(dispatch("VOICE_STATE_UPDATE", sequence, &json!({
                    "guild_id":"1","channel_id":channel,"user_id":"42","session_id":"fixture",
                    "deaf":false,"mute":false,"self_deaf":false,"self_mute":true,"self_video":false,"suppress":false
                }))).await?;
        if !channel.is_null() {
          joined = true;
          sequence += 1;
          // Acknowledge the gateway join while leaving the media endpoint unavailable.
          socket
            .send(dispatch(
              "VOICE_SERVER_UPDATE",
              sequence,
              &json!({"guild_id":"1","token":"voice","endpoint":"127.0.0.1:1"}),
            ))
            .await?;
        }
      }
      Some(1) => {
        socket
          .send(Message::Text(r#"{"op":11,"d":null}"#.into()))
          .await?;
      }
      _ => (),
    }
  }
  Ok(())
}

#[test]
fn programming_panics_stop_the_process() -> Result<()> {
  if env::var_os("BOTGE_PANIC_FIXTURE").is_some() {
    install_fatal_panic_hook();
    // A background-thread panic must terminate the process before it can be joined.
    #[expect(
      clippy::panic,
      reason = "Exercises process termination after a worker panic"
    )]
    let thread = std::thread::spawn(|| std::panic::panic_any("fixture programming bug"));
    drop(thread.join());
    return Ok(());
  }
  let output = std::process::Command::new(env::current_exe()?)
    .args([
      "--exact",
      "tests::programming_panics_stop_the_process",
      "--nocapture",
    ])
    .env("BOTGE_PANIC_FIXTURE", "1")
    .output()?;
  assert_eq!(output.status.code(), Some(101));
  assert!(String::from_utf8_lossy(&output.stderr).contains("fixture programming bug"));
  #[cfg(unix)]
  {
    use std::os::unix::process::ExitStatusExt as _;
    assert_eq!(output.status.signal(), None)
  };
  Ok(())
}

#[tokio::test]
async fn rejects_activity_startup_when_identity_or_listener_is_unavailable() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let store = Arc::new(Store::open(&directory.path().join("botge.redb"))?);
  let emotes = Arc::new(Application::new(
    config::Providers::default(),
    Arc::clone(&store),
  )?);
  let valid = TestServer::start(botge_discord::test_support::fixture_routes()).await?;
  let rejected = TestServer::start(Router::new().route(
    "/api/v10/users/@me",
    get(|| async {
      (
        StatusCode::SERVICE_UNAVAILABLE,
        Json(json!({"code":0,"message":"unavailable"})),
      )
    }),
  ))
  .await?;
  let occupied = TcpListener::bind("127.0.0.1:0").await?;
  let key = ed25519_dalek::SigningKey::from_bytes(&[19; 32]);
  for (server, address_error) in [(&valid, true), (&rejected, false)] {
    let options = ActivityOptions {
      secret: "fixture".into(),
      public_key: hex::encode(key.verifying_key().as_bytes()),
      application_id: NonZeroU64::MIN,
      address: occupied.local_addr()?,
      app_api: botge_activity::AppApi::Disabled,
    };
    let error = activity_server(
      Some(options),
      &Arc::new(http_for(server)),
      discord::Gateway {
        cache: Arc::new(serenity::cache::Cache::new()),
        ready: watch::channel(true).1,
        members: discord::MemberCache::default(),
      },
      Arc::clone(&emotes),
      Arc::new(Notify::new()),
    )
    .await
    .err()
    .context("invalid Activity startup was accepted")?;
    if address_error {
      assert_eq!(
        error
          .downcast_ref::<std::io::Error>()
          .map(std::io::Error::kind),
        Some(std::io::ErrorKind::AddrInUse)
      );
    } else {
      assert!(error.is::<serenity::Error>());
    }
  }
  Ok(())
}

#[cfg(unix)]
#[tokio::test]
async fn handles_termination_in_an_isolated_process() -> Result<()> {
  if let Some(mode) = env::var_os("BOTGE_SIGNAL_FIXTURE") {
    let signal = shutdown_signal();
    tokio::pin!(signal);
    assert!(futures_util::poll!(signal.as_mut()).is_pending());
    let status = tokio::process::Command::new("kill")
      .arg(if mode == "interrupt" { "-INT" } else { "-TERM" })
      .arg(std::process::id().to_string())
      .status()
      .await?;
    assert!(status.success());
    tokio::time::timeout(Duration::from_secs(2), signal).await??;
    return Ok(());
  }
  for mode in ["interrupt", "terminate"] {
    let output = tokio::process::Command::new(env::current_exe()?)
      .args([
        "--exact",
        "tests::handles_termination_in_an_isolated_process",
        "--nocapture",
      ])
      .env("BOTGE_SIGNAL_FIXTURE", mode)
      .output()
      .await?;
    assert!(
      output.status.success(),
      "signal fixture failed: {}",
      String::from_utf8_lossy(&output.stderr)
    );
  }
  Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn aborts_queued_provider_work_and_reports_startup_and_shutdown_failures() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let config = directory.path().join("botge.config.json");
  std::fs::write(&config, r#"{"general":{"use7TVGlobalEmotes":true}}"#)?;
  let http = TestServer::start(botge_discord::test_support::fixture_routes()).await?;
  let occupied = TcpListener::bind("127.0.0.1:0").await?;
  for busy in [true, false] {
    let options = Options {
      token: "fixture".into(),
      data: directory.path().into(),
      activity: None,
      cache: None,
      quantum: None,
      chemistry: None,
      analysis: None,
      robotics: None,
      orbital: None,
      register_commands: false,
      prefix_compose: false,
      health_address: if busy {
        occupied.local_addr()?
      } else {
        "127.0.0.1:0".parse()?
      },
    };
    // On this current-thread runtime, spawned tasks cannot run until this task yields.
    // The ready shutdown aborts the provider before any 7TV contact; REST uses loopback.
    let result = run(options, http_for(&http), &config, async {
      Err(std::io::Error::other("fixture shutdown failure"))
    })
    .await;
    let error = result
      .err()
      .context("startup or shutdown failure was lost")?;
    assert!(error.to_string().contains(if busy {
      "could not bind health listener"
    } else {
      "could not listen for shutdown"
    }));
  }
  Ok(())
}

#[test]
fn loads_runtime_configuration_and_rejects_partial_activity_credentials() -> Result<()> {
  assert!(Options::read(&|_| None).is_err());
  let mut env = HashMap::from([("DISCORD_TOKEN", "fixture")]);
  let options = Options::read(&|key| env.get(key).map(ToString::to_string))?;
  assert!(options.activity.is_none());
  assert!(!options.prefix_compose);
  assert_eq!(options.data, PathBuf::from("data"));
  env.insert("HEALTH_BIND_HOST", "invalid");
  assert!(Options::read(&|key| env.get(key).map(ToString::to_string)).is_err());
  env.remove("HEALTH_BIND_HOST");
  env.insert("DISCORD_ACTIVITY_CLIENT_SECRET", "fixture");
  assert!(Options::read(&|key| env.get(key).map(ToString::to_string)).is_err());
  env.insert("DISCORD_ACTIVITY_PUBLIC_KEY", "fixture");
  assert!(Options::read(&|key| env.get(key).map(ToString::to_string)).is_err());
  env.insert("DISCORD_ACTIVITY_CLIENT_SECRET", "");
  env.insert("APP_ID", "42");
  assert!(Options::read(&|key| env.get(key).map(ToString::to_string)).is_err());
  env.insert("DISCORD_ACTIVITY_CLIENT_SECRET", "fixture");
  env.extend([
    ("APP_ID", "42"),
    ("BOTGE_DATA_DIR", "/fixture"),
    ("LOCAL_CACHE_BASE", "http://nginx"),
    ("BOTGE_REGISTER_COMMANDS", "true"),
    ("BOTGE_ENABLE_PREFIX_COMPOSE", "true"),
  ]);
  let options = Options::read(&|key| env.get(key).map(ToString::to_string))?;
  assert_eq!(
    options
      .activity
      .map(|api| (api.address.to_string(), api.app_api)),
    Some(("127.0.0.1:3080".into(), botge_activity::AppApi::Disabled))
  );
  env.insert("BOTGE_APP_API", "true");
  let options = Options::read(&|key| env.get(key).map(ToString::to_string))?;
  assert_eq!(
    options.activity.map(|api| api.app_api),
    Some(botge_activity::AppApi::Enabled)
  );
  assert!(options.cache.is_some() && options.register_commands);
  assert!(options.prefix_compose);
  env.insert("ACTIVITY_BIND_HOST", "invalid");
  assert!(Options::read(&|key| env.get(key).map(ToString::to_string)).is_err());
  env.insert("ACTIVITY_BIND_HOST", "::1");
  assert_matches!(
    Options::read(&|key| env.get(key).map(ToString::to_string)).map(|_| ()),
    Ok(())
  );
  env.insert("LOCAL_CACHE_BASE", "invalid");
  assert!(Options::read(&|key| env.get(key).map(ToString::to_string)).is_err());
  Ok(())
}

#[test]
fn enables_quantum_only_with_a_valid_sidecar_url() {
  let read = |pairs: &[(&str, &str)]| {
    let mut env = HashMap::from([("DISCORD_TOKEN", "fixture")]);
    env.extend(pairs.iter().copied());
    Options::read(&|key| env.get(key).map(ToString::to_string)).map(|options| options.quantum)
  };
  assert_matches!(read(&[]), Ok(None));
  // Compose passes both variables through, blank when the operator leaves them unset.
  assert_matches!(
    read(&[("BOTGE_QUANTUM_URL", " "), ("BOTGE_QUANTUM_SECRET", "")]),
    Ok(None)
  );
  assert_matches!(
    read(&[("BOTGE_QUANTUM_URL", "http://quantum:3090")]),
    Ok(Some(_))
  );
  assert_matches!(
    read(&[
      ("BOTGE_QUANTUM_URL", "http://quantum:3090"),
      ("BOTGE_QUANTUM_SECRET", "fixture")
    ]),
    Ok(Some(_))
  );
  for invalid in [
    &[("BOTGE_QUANTUM_URL", "quantum:3090")][..],
    &[("BOTGE_QUANTUM_URL", "not a url")],
    &[("BOTGE_QUANTUM_SECRET", "fixture")],
  ] {
    assert!(read(invalid).is_err(), "{invalid:?}");
  }
}

#[test]
fn warns_when_a_sidecar_url_has_no_secret() -> Result<()> {
  let logs = botge_test_support::TestLogs::default();
  tracing::subscriber::with_default(logs.subscriber(), || {
    let env = HashMap::from([
      ("DISCORD_TOKEN", "fixture"),
      ("BOTGE_QUANTUM_URL", "http://quantum:3090"),
      ("BOTGE_CHEMISTRY_URL", "http://chemistry:3091"),
      ("BOTGE_CHEMISTRY_SECRET", "fixture"),
    ]);
    let options = Options::read(&|key| env.get(key).map(ToString::to_string));
    assert!(options.is_ok_and(|options| options.quantum.is_some()));
  });
  let text = logs.text()?;
  assert_eq!(
    text
      .matches("sidecar URL is set without its secret")
      .count(),
    1
  );
  assert!(text.contains("BOTGE_QUANTUM_SECRET"));
  assert!(!text.contains("BOTGE_CHEMISTRY_SECRET"));
  Ok(())
}

#[test]
fn enables_chemistry_only_with_a_valid_sidecar_url() {
  let read = |pairs: &[(&str, &str)]| {
    let mut env = HashMap::from([("DISCORD_TOKEN", "fixture")]);
    env.extend(pairs.iter().copied());
    Options::read(&|key| env.get(key).map(ToString::to_string)).map(|options| options.chemistry)
  };
  assert_matches!(read(&[]), Ok(None));
  assert_matches!(
    read(&[("BOTGE_CHEMISTRY_URL", " "), ("BOTGE_CHEMISTRY_SECRET", "")]),
    Ok(None)
  );
  assert_matches!(
    read(&[("BOTGE_CHEMISTRY_URL", "http://chemistry:3091")]),
    Ok(Some(_))
  );
  assert_matches!(
    read(&[
      ("BOTGE_CHEMISTRY_URL", "http://chemistry:3091"),
      ("BOTGE_CHEMISTRY_SECRET", "fixture")
    ]),
    Ok(Some(_))
  );
  for invalid in [
    &[("BOTGE_CHEMISTRY_URL", "chemistry:3091")][..],
    &[("BOTGE_CHEMISTRY_URL", "not a url")],
    &[("BOTGE_CHEMISTRY_SECRET", "fixture")],
  ] {
    assert!(read(invalid).is_err(), "{invalid:?}");
  }
}

#[test]
fn enables_analysis_only_with_a_valid_sidecar_url() {
  let read = |pairs: &[(&str, &str)]| {
    let mut env = HashMap::from([("DISCORD_TOKEN", "fixture")]);
    env.extend(pairs.iter().copied());
    Options::read(&|key| env.get(key).map(ToString::to_string)).map(|options| options.analysis)
  };
  assert_matches!(read(&[]), Ok(None));
  assert_matches!(
    read(&[("BOTGE_ANALYSIS_URL", " "), ("BOTGE_ANALYSIS_SECRET", "")]),
    Ok(None)
  );
  assert_matches!(
    read(&[("BOTGE_ANALYSIS_URL", "http://analysis:3092")]),
    Ok(Some(_))
  );
  assert_matches!(
    read(&[
      ("BOTGE_ANALYSIS_URL", "http://analysis:3092"),
      ("BOTGE_ANALYSIS_SECRET", "fixture")
    ]),
    Ok(Some(_))
  );
  for invalid in [
    &[("BOTGE_ANALYSIS_URL", "analysis:3092")][..],
    &[("BOTGE_ANALYSIS_URL", "not a url")],
    &[("BOTGE_ANALYSIS_SECRET", "fixture")],
  ] {
    assert!(read(invalid).is_err(), "{invalid:?}");
  }
}

#[test]
fn enables_robotics_only_with_a_valid_sidecar_url() {
  let read = |pairs: &[(&str, &str)]| {
    let mut env = HashMap::from([("DISCORD_TOKEN", "fixture")]);
    env.extend(pairs.iter().copied());
    Options::read(&|key| env.get(key).map(ToString::to_string)).map(|options| options.robotics)
  };
  assert_matches!(read(&[]), Ok(None));
  assert_matches!(
    read(&[("BOTGE_ROBOTICS_URL", " "), ("BOTGE_ROBOTICS_SECRET", "")]),
    Ok(None)
  );
  assert_matches!(
    read(&[("BOTGE_ROBOTICS_URL", "http://robotics:3093")]),
    Ok(Some(_))
  );
  assert_matches!(
    read(&[
      ("BOTGE_ROBOTICS_URL", "http://robotics:3093"),
      ("BOTGE_ROBOTICS_SECRET", "fixture")
    ]),
    Ok(Some(_))
  );
  for invalid in [
    &[("BOTGE_ROBOTICS_URL", "robotics:3093")][..],
    &[("BOTGE_ROBOTICS_URL", "not a url")],
    &[("BOTGE_ROBOTICS_SECRET", "fixture")],
  ] {
    assert!(read(invalid).is_err(), "{invalid:?}");
  }
}

#[test]
fn enables_orbital_only_with_a_valid_sidecar_url() {
  let read = |pairs: &[(&str, &str)]| {
    let mut env = HashMap::from([("DISCORD_TOKEN", "fixture")]);
    env.extend(pairs.iter().copied());
    Options::read(&|key| env.get(key).map(ToString::to_string)).map(|options| options.orbital)
  };
  assert_matches!(read(&[]), Ok(None));
  assert_matches!(
    read(&[("BOTGE_ORBITAL_URL", " "), ("BOTGE_ORBITAL_SECRET", "")]),
    Ok(None)
  );
  assert_matches!(
    read(&[("BOTGE_ORBITAL_URL", "http://orbital:3094")]),
    Ok(Some(_))
  );
  assert_matches!(
    read(&[
      ("BOTGE_ORBITAL_URL", "http://orbital:3094"),
      ("BOTGE_ORBITAL_SECRET", "fixture")
    ]),
    Ok(Some(_))
  );
  for invalid in [
    &[("BOTGE_ORBITAL_URL", "orbital:3094")][..],
    &[("BOTGE_ORBITAL_URL", "not a url")],
    &[("BOTGE_ORBITAL_SECRET", "fixture")],
  ] {
    assert!(read(invalid).is_err(), "{invalid:?}");
  }
}

#[test]
fn only_requests_message_content_when_prefix_compose_is_enabled() {
  let default =
    GatewayIntents::GUILDS | GatewayIntents::GUILD_MEMBERS | GatewayIntents::GUILD_VOICE_STATES;
  assert_eq!(gateway_intents(false), default);
  assert_eq!(
    gateway_intents(true),
    default
      | GatewayIntents::GUILD_MESSAGES
      | GatewayIntents::DIRECT_MESSAGES
      | GatewayIntents::MESSAGE_CONTENT
  );
}

#[tokio::test]
#[expect(
  clippy::too_many_lines,
  reason = "Keep the sequential fixture setup, actions, and assertions in one scenario"
)]
async fn starts_gateway_and_http_reconciles_voice_and_handles_shutdown() -> Result<()> {
  drop(
    tracing_subscriber::fmt()
      .with_max_level(tracing::Level::INFO)
      .with_test_writer()
      .try_init(),
  );
  let dir = tempfile::tempdir()?;
  let db = dir.path().join("botge.redb");
  let guild = NonZeroU64::MIN;
  let mut voice = settings::VoiceSettings {
    channel_id: Some("42".into()),
    status_enabled: true,
    status_emoji: Some("wave".into()),
  };
  {
    let store = Store::open(&db)?;
    store.save_voice_settings(guild, &voice)?;
    store.add_emote(
      botge_storage::CatalogEditor::system(guild),
      botge_test_support::example("Wave", "1"),
    )?
  };

  let listener = TcpListener::bind("127.0.0.1:0").await?;
  let url = format!("ws://{}", listener.local_addr()?);
  let (state_tx, mut state_rx) = mpsc::unbounded_channel();
  let gateway_url = url.clone();
  let ws = tokio::spawn(async move {
    let (stream, _) = listener.accept().await?;
    gateway(stream, &gateway_url, state_tx).await
  });

  let bind = TcpListener::bind("127.0.0.1:0").await?;
  let activity_address = bind.local_addr()?;
  drop(bind);
  let (status_tx, mut status_rx) = mpsc::unbounded_channel();
  let (reply_tx, mut reply_rx) = mpsc::unbounded_channel();
  let (message_tx, mut message_rx) = mpsc::unbounded_channel();
  let pixel = png_pixel()?;
  let http = TestServer::start(
    botge_discord::test_support::fixture_routes()
      .route(
        "/api/v10/gateway",
        get(move || async move { Json(json!({"url":url})) }),
      )
      .route(
        "/api/v10/channels/42/voice-status",
        put(move |Json(body): Json<Value>| async move {
          drop(status_tx.send(body));
          StatusCode::NO_CONTENT
        }),
      )
      .route(
        "/api/v10/interactions/9/interaction/callback",
        post(|| async { StatusCode::NO_CONTENT }),
      )
      .route("/7tv/emote/1/2x.png", get(move || async move { pixel }))
      .route(
        "/api/v10/channels/42/messages",
        post(move |body: axum::body::Bytes| async move {
          if body.starts_with(b"{") {
            return (
              StatusCode::BAD_REQUEST,
              Json(serenity::all::Message::default()),
            );
          }
          drop(message_tx.send(body));
          (StatusCode::OK, Json(serenity::all::Message::default()))
        }),
      )
      .route(
        "/api/v10/webhooks/42/interaction/messages/@original",
        patch(move |Json(body): Json<Value>| async move {
          drop(reply_tx.send(body));
          StatusCode::BAD_REQUEST
        }),
      ),
  )
  .await?;
  let key = ed25519_dalek::SigningKey::from_bytes(&[23; 32]);
  let options = Options {
    token: "fixture".into(),
    data: dir.path().into(),
    cache: Some(http.origin.clone()),
    quantum: Some(QuantumClient::new(&http.origin, None)?),
    chemistry: None,
    analysis: None,
    robotics: None,
    orbital: None,
    register_commands: true,
    prefix_compose: true,
    health_address: "127.0.0.1:0".parse()?,
    activity: Some(ActivityOptions {
      secret: "fixture".into(),
      public_key: hex::encode(key.verifying_key().as_bytes()),
      application_id: NonZeroU64::MIN,
      address: activity_address,
      app_api: botge_activity::AppApi::Disabled,
    }),
  };
  let (cancel, shutdown) = tokio::sync::oneshot::channel();
  let config_path = dir.path().join("botge.config.json");
  std::fs::write(&config_path, r#"{"general":{"use7TVAddedEmotes":true}}"#)?;
  let runtime = tokio::spawn(async move {
    run(options, http_for(&http), &config_path, async {
      #[expect(
        clippy::let_underscore_must_use,
        reason = "Both a shutdown message and sender closure terminate the fixture"
      )]
      let _ = shutdown.await;
      Ok(())
    })
    .await
  });

  let result = async {
    while let Some(channel) = state_rx.recv().await {
      if channel == json!(42) || channel == json!("42") {
        break;
      }
    }
    assert_eq!(status_rx.recv().await, Some(json!({"status":"wave"})));
    assert!(
      reply_rx
        .recv()
        .await
        .and_then(|reply| reply.get("content").cloned())
        .and_then(|content| content.as_str().map(ToString::to_string))
        .is_some_and(|content| content.contains("None of those emote names matched uniquely"))
    );
    let reply = message_rx.recv().await.context("missing prefix reply")?;
    let png = reply
      .windows(8)
      .position(|chunk| chunk == b"\x89PNG\r\n\x1a\n")
      .context("missing PNG attachment")?;
    // Two native 1 px fixture emotes and a 1 px gap.
    assert_eq!(
      png_dimensions(reply.get(png..).context("missing PNG data")?)?,
      (3, 1)
    );
    let reply = String::from_utf8_lossy(&reply);
    assert!(reply.contains("emotes.png"));
    assert!(reply.contains(r#""message_id":"12""#));
    assert!(reply.contains(r#""replied_user":false"#));
    assert_matches!(message_rx.try_recv(), Err(TryRecvError::Empty));
    let http = reqwest::Client::new();
    assert_eq!(
      http
        .get(format!("http://{activity_address}/healthz"))
        .send()
        .await?
        .status(),
      StatusCode::NO_CONTENT
    );

    let now = std::time::SystemTime::now()
      .duration_since(std::time::UNIX_EPOCH)?
      .as_secs();
    let payload = json!({"created_at":now,"expires_at":now + 60}).to_string();
    let signature = key.sign(payload.as_bytes());
    let response = http.post(format!("http://{activity_address}/settings/voice"))
            .header("x-discord-proxy-payload", STANDARD.encode(payload))
            .header("x-signature-ed25519", STANDARD.encode(signature.to_bytes()))
            .header("x-signature-timestamp", now)
            // The fixture exchanges the owner's code for the token "2".
            .bearer_auth("2")
            .json(&json!({"guildId":"1","voice":{"channelId":null,"statusEnabled":true,"statusEmoji":"wave"}}))
            .send().await?;
    assert_eq!(response.status(), StatusCode::OK);
    assert_eq!(state_rx.recv().await, Some(Value::Null));
    Ok::<_, anyhow::Error>(())
  };
  let result = tokio::time::timeout(Duration::from_secs(15), result).await;
  #[expect(
    clippy::let_underscore_must_use,
    reason = "The runtime may already have exited while the fixture tears down"
  )]
  let _ = cancel.send(());
  let runtime = tokio::time::timeout(Duration::from_secs(5), runtime).await?;
  ws.abort();
  runtime??;
  result.context("gateway fixture did not receive a voice or interaction update")??;
  voice.channel_id = None;
  let store = Store::open(&db)?;
  assert_eq!(store.voice_settings(guild)?, voice);
  Ok(())
}

#[tokio::test]
async fn keeps_disabled_activity_idle_and_rejects_invalid_api_configuration() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let store = Arc::new(Store::open(&dir.path().join("botge.redb"))?);
  let emotes = Arc::new(Application::new(
    config::Providers::default(),
    Arc::clone(&store),
  )?);
  let http = Arc::new(Http::new("fixture"));
  let changed = Arc::new(Notify::new());
  assert!(
    activity_server(
      None,
      &http,
      discord::Gateway {
        cache: Arc::new(serenity::cache::Cache::new()),
        ready: watch::channel(true).1,
        members: discord::MemberCache::default(),
      },
      Arc::clone(&emotes),
      Arc::clone(&changed),
    )
    .await?
    .is_none()
  );
  let activity = ActivityOptions {
    secret: "fixture".into(),
    public_key: "bad-key".into(),
    application_id: NonZeroU64::MIN,
    address: "127.0.0.1:0".parse()?,
    app_api: botge_activity::AppApi::Disabled,
  };
  assert_matches!(
    activity_server(
      Some(activity),
      &http,
      discord::Gateway {
        cache: Arc::new(serenity::cache::Cache::new()),
        ready: watch::channel(true).1,
        members: discord::MemberCache::default(),
      },
      emotes,
      changed,
    )
    .await,
    Err(_)
  );
  assert_matches!(
    tokio::time::timeout(Duration::from_millis(1), serve_activity(None)).await,
    Err(_)
  );
  assert_matches!(
    tokio::time::timeout(Duration::from_millis(1), shutdown_signal()).await,
    Err(_)
  );
  Ok(())
}

#[tokio::test]
async fn refuses_to_start_with_an_unusable_data_path_or_invalid_config() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let config_path = directory.path().join("botge.config.json");
  std::fs::write(&config_path, "invalid JSON")?;
  let corrupt_data = directory.path().join("corrupt");
  std::fs::create_dir_all(&corrupt_data)?;
  let corrupt_database = corrupt_data.join("botge.redb");
  std::fs::write(&corrupt_database, "invalid database")?;
  for (data, expected) in [
    (config_path.clone(), "could not create the data directory"),
    (directory.path().join("data"), "invalid configuration"),
    (corrupt_data, "could not open"),
  ] {
    let mut options = Options::read(&|key| (key == "DISCORD_TOKEN").then(|| "fixture".into()))?;
    options.data = data;
    let result = run(
      options,
      Http::new("fixture"),
      &config_path,
      std::future::pending(),
    )
    .await;
    let error = result
      .err()
      .context("invalid startup configuration was accepted")?;
    assert!(error.to_string().contains(expected));
  }
  assert_eq!(
    std::fs::read(&corrupt_database)?.as_slice(),
    b"invalid database"
  );
  Ok(())
}

#[test]
fn initializes_tls_for_clients_with_multiple_provider_features() -> Result<()> {
  initialize_tls();
  initialize_tls();
  let provider = rustls::crypto::CryptoProvider::get_default()
    .context("initialize_tls installs a default crypto provider")?;
  // Voice/websocket clients rely on the installed default provider.
  drop(
    rustls::ClientConfig::builder_with_provider(Arc::clone(provider))
      .with_safe_default_protocol_versions()?
      .with_root_certificates(rustls::RootCertStore::empty())
      .with_no_client_auth(),
  );
  Ok(())
}

#[tokio::test]
async fn rejects_activity_configuration_and_discord_identity_before_gateway_start() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let config = directory.path().join("botge.config.json");
  std::fs::write(&config, "{}")?;
  let gateway = || async { Json(json!({"url":"ws://127.0.0.1:1"})) };
  let valid = TestServer::start(
    botge_discord::test_support::fixture_routes().route("/api/v10/gateway", get(gateway)),
  )
  .await?;
  let invalid = TestServer::start(Router::new().route("/api/v10/gateway", get(gateway))).await?;
  for stage in 0..2 {
    let options = Options {
      token: "fixture".into(),
      data: directory.path().join(format!("stage-{stage}")),
      cache: None,
      quantum: None,
      chemistry: None,
      analysis: None,
      robotics: None,
      orbital: None,
      register_commands: false,
      prefix_compose: false,
      health_address: "127.0.0.1:0".parse()?,
      activity: (stage == 1).then_some(ActivityOptions {
        secret: "fixture".into(),
        public_key: "invalid key".into(),
        application_id: NonZeroU64::MIN,
        address: "127.0.0.1:0".parse()?,
        app_api: botge_activity::AppApi::Disabled,
      }),
    };
    let server = if stage == 0 { &invalid } else { &valid };
    let error = tokio::time::timeout(
      Duration::from_secs(2),
      run(options, http_for(server), &config, std::future::pending()),
    )
    .await?
    .err()
    .context("startup failure was lost")?;
    if stage == 0 {
      assert!(
        error.to_string().contains("Discord gateway stopped"),
        "{error:#}"
      );
    }
  }
  Ok(())
}

#[tokio::test]
async fn exposes_activity_listener_diagnostics_before_a_subscriber_is_installed() -> Result<()> {
  let Some(logs) = botge_test_support::legacy_logging_fixture(
    "tests::exposes_activity_listener_diagnostics_before_a_subscriber_is_installed",
  )?
  else {
    return Ok(());
  };
  let listener = TcpListener::bind("127.0.0.1:0").await?;
  assert_matches!(
    tokio::time::timeout(
      Duration::from_millis(10),
      serve_activity(Some((listener, Router::new())))
    )
    .await,
    Err(_)
  );
  assert!(logs.text()?.contains("Activity API listening"));
  Ok(())
}
