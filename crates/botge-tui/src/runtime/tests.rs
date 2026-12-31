//! Headless `MockDriver` and loopback Axum tests for `botge_tui::runtime`.
#![expect(
  clippy::missing_panics_doc,
  clippy::missing_errors_doc,
  clippy::assert_is_empty,
  reason = "runtime integration tests assert state transitions cleanly"
)]

use std::{collections::VecDeque, sync::Arc, time::Duration};

use anyhow::{Context as _, Result};
use axum::{
  Json, Router,
  routing::{get, post},
};
use crossterm::event::{Event, KeyCode, KeyEvent, KeyEventKind, KeyModifiers};
use ratatui::{Terminal, backend::TestBackend, layout::Rect};
use serde_json::{Value, json};
use tempfile::tempdir;
use tokio::{io::AsyncWriteExt as _, net::TcpListener, sync::mpsc};
use url::Url;

use super::{
  AsyncMsg, LiveSession, SessionContext, TerminalDriver, apply_async_msg, build_halfblocks,
  default_token_store, dispatch_cli, dispatch_effects, emit_native_preview, handle_config_command,
  handle_logout_command, init_tracing, run_tui_session,
};
use crate::{
  api::{ApiError, BotgeClient, SevenTvClient},
  auth::{DiscordOAuth, MemoryTokenStore, OAuthTokens, PkcePair, TokenStore as _},
  cache::DiskCache,
  config::{AppPaths, Cli, Command, ConfigAction, FileConfig, GraphicsPreference},
  graphics::{AnimationClock, EnvSnapshot, GraphicsProtocol, HalfBlockGrid},
  media::{DecodedEmote, EmoteFrame},
  state::{AppState, AuthStatus, Effect, Section},
  ui::{UiLayout, render},
  wire::{
    CatalogEdit, CatalogEmote, CatalogHistoryResponse, CatalogPage, CatalogPreview,
    CatalogRevision, DiscoveryEmote, DiscoveryPage, EmoteAction, EmoteChange,
    EmoteSettingsResponse, GuildEmotesPayload, SharedGuild, VoiceSettings, VoiceSettingsResponse,
  },
};

struct MockDriver {
  events: VecDeque<Option<Event>>,
  overlays: Vec<String>,
  cleared: usize,
  entered: bool,
  exited: bool,
  terminal: Terminal<TestBackend>,
}

impl MockDriver {
  fn new(events: Vec<Option<Event>>) -> Result<Self> {
    let backend = TestBackend::new(90, 26);
    let terminal = Terminal::new(backend).context("init TestBackend")?;
    Ok(Self {
      events: events.into(),
      overlays: Vec::new(),
      cleared: 0,
      entered: false,
      exited: false,
      terminal,
    })
  }
}

impl TerminalDriver for MockDriver {
  fn enter(&mut self) -> Result<()> {
    self.entered = true;
    Ok(())
  }

  fn exit(&mut self) -> Result<()> {
    self.exited = true;
    Ok(())
  }

  fn poll_event(&mut self, _timeout: Duration) -> Result<Option<Event>> {
    Ok(
      self
        .events
        .pop_front()
        .unwrap_or_else(|| Some(press_event(KeyCode::Char('q')))),
    )
  }

  fn draw(&mut self, state: &AppState, preview: Option<&HalfBlockGrid>) -> Result<UiLayout> {
    let mut layout = UiLayout::default();
    self.terminal.draw(|frame| {
      layout = render(frame, state, preview);
    })?;
    Ok(layout)
  }

  fn emit_overlay(&mut self, _col: u16, _row: u16, sequence: &str) -> Result<()> {
    self.overlays.push(sequence.to_owned());
    Ok(())
  }

  fn clear_overlay(&mut self) -> Result<()> {
    self.cleared += 1;
    Ok(())
  }
}

const fn press_event(code: KeyCode) -> Event {
  Event::Key(KeyEvent::new_with_kind(
    code,
    KeyModifiers::NONE,
    KeyEventKind::Press,
  ))
}

fn sample_png_bytes() -> Vec<u8> {
  let img = image::RgbaImage::from_pixel(2, 2, image::Rgba([255, 0, 128, 255]));
  let mut bytes = Vec::new();
  let mut cursor = std::io::Cursor::new(&mut bytes);
  drop(img.write_to(&mut cursor, image::ImageFormat::Png));
  bytes
}

fn sample_decoded() -> DecodedEmote {
  DecodedEmote {
    width: 2,
    height: 2,
    frames: vec![
      EmoteFrame {
        rgba: [255_u8, 0, 128, 255].repeat(4),
        delay_ms: 40,
      },
      EmoteFrame {
        rgba: [0_u8, 255, 128, 255].repeat(4),
        delay_ms: 40,
      },
    ],
  }
}

fn catalog_routes() -> Router {
  Router::new()
    .route(
      "/app/v1/guilds",
      post(|| async {
        Json(json!({
          "guilds": [{
            "id": "111111111111111111",
            "name": "Alpha",
            "icon": null,
            "administrator": true
          }]
        }))
      }),
    )
    .route(
      "/app/v1/catalog",
      post(|| async {
        Json(json!({
          "message": "Loaded 1 emote.",
          "emotes": [{
            "name": "KEKW",
            "source": "7TV",
            "image": "/7tv-cdn/emote/e1/2x.webp",
            "preview": null,
            "animated": false,
            "overlaying": false,
            "tags": ["laugh"],
            "added": true,
            "sevenTvId": "e1",
            "composeToken": null
          }],
          "canManageEmotes": true,
          "canComposeDiscovery": false
        }))
      }),
    )
    .route(
      "/app/v1/emotes",
      post(|| async { Json(json!({ "message": "Added.", "added": true })) }),
    )
    .route(
      "/app/v1/emotes/remove",
      post(|| async { Json(json!({ "message": "Removed.", "removed": true })) }),
    )
    .route(
      "/app/v1/emotes/batch",
      post(|| async { Json(json!([{ "emoteId": "e1", "ok": true, "message": "Done." }])) }),
    )
    .route(
      "/app/v1/catalog/history",
      post(|| async {
        Json(json!({
          "currentRevision": 2,
          "revisions": [{
            "revision": 1,
            "recordedAt": 1_700_000_000,
            "actorId": null,
            "edit": { "kind": "baseline" }
          }]
        }))
      }),
    )
    .route(
      "/app/v1/catalog/history/preview",
      post(|| async {
        Json(json!({
          "currentRevision": 2,
          "targetRevision": 1,
          "added": ["Wave"],
          "removed": [],
          "updated": [],
          "orderChanged": false,
          "currentSettings": { "sevenTvSet": null, "allowEveryone": false, "allowedRoles": [] },
          "restoredSettings": { "sevenTvSet": null, "allowEveryone": false, "allowedRoles": [] }
        }))
      }),
    )
    .route(
      "/app/v1/catalog/history/restore",
      post(|| async { Json(json!({ "currentRevision": 3 })) }),
    )
    .route(
      "/app/v1/catalog/watch",
      post(|| async { Json(json!({ "ticket": "t1" })) }),
    )
}

fn settings_and_external_routes() -> Router {
  Router::new()
    .route(
      "/app/v1/settings/border/read",
      post(|| async { Json(json!({ "color": "112233" })) }),
    )
    .route(
      "/app/v1/settings/border",
      post(|Json(body): Json<Value>| async move { Json(body) }),
    )
    .route(
      "/app/v1/settings",
      post(|| async {
        Json(json!({
          "voice": { "channelId": null, "statusEnabled": false, "statusEmoji": null },
          "channels": [{ "id": "222222222222222222", "name": "General" }]
        }))
      }),
    )
    .route(
      "/app/v1/settings/voice",
      post(|Json(body): Json<Value>| async move {
        let voice = body.get("voice").cloned().unwrap_or_else(|| json!({}));
        Json(json!({ "voice": voice, "channels": [] }))
      }),
    )
    .route(
      "/app/v1/settings/emotes/read",
      post(|| async {
        Json(json!({
          "sevenTvSet": null,
          "allowEveryone": false,
          "allowedRoles": [],
          "roles": []
        }))
      }),
    )
    .route(
      "/app/v1/settings/emotes",
      post(|Json(body): Json<Value>| async move {
        let mut obj = body
          .get("emotes")
          .and_then(Value::as_object)
          .cloned()
          .unwrap_or_default();
        obj.insert("roles".to_owned(), json!([]));
        Json(Value::Object(obj))
      }),
    )
    .route(
      "/v4/gql",
      post(|| async {
        Json(json!({
          "data": {
            "emotes": {
              "search": {
                "pageCount": 1,
                "items": [{
                  "id": "e1",
                  "defaultName": "KEKW",
                  "flags": 0,
                  "tags": [],
                  "host": { "url": "//cdn.7tv.app/emote/e1" }
                }]
              }
            }
          }
        }))
      }),
    )
    .route(
      "/discord/token",
      post(|| async {
        Json(json!({
          "access_token": "fresh-tok",
          "refresh_token": "ref-tok",
          "expires_in": 3600,
          "scope": "identify"
        }))
      }),
    )
    .route("/discord/revoke", post(|| async { Json(json!({})) }))
}

async fn spawn_mock_backend() -> Result<(String, String, String, tokio::task::JoinHandle<()>)> {
  let app = catalog_routes().merge(settings_and_external_routes());
  let listener = TcpListener::bind(("127.0.0.1", 0)).await?;
  let addr = listener.local_addr()?;
  let base = format!("http://{addr}");
  let gql = format!("{base}/v4/gql");
  let discord_base = format!("{base}/discord");
  let handle = tokio::spawn(async move {
    drop(axum::serve(listener, app).await);
  });
  Ok((base, gql, discord_base, handle))
}

fn make_session(
  dir: &std::path::Path,
  base: &str,
  gql: &str,
  discord_base: &str,
  protocol: GraphicsProtocol,
) -> Result<LiveSession> {
  let (msg_tx, _msg_rx) = mpsc::unbounded_channel();
  let (watch_tx, _watch_rx) = mpsc::unbounded_channel();
  let api = BotgeClient::new(base)?;
  let seventv = SevenTvClient::with_endpoint(Url::parse(gql)?)?;
  let discord = DiscordOAuth::with_endpoints(
    "123456789012345678",
    Url::parse(&format!("{discord_base}/authorize"))?,
    Url::parse(&format!("{discord_base}/token"))?,
    Url::parse(&format!("{discord_base}/revoke"))?,
  )?;
  let cache = DiskCache::new(dir.join("cache"), 1024 * 1024);
  let store = Arc::new(MemoryTokenStore::new(Some(OAuthTokens::ephemeral("tok"))));
  let ctx = SessionContext {
    api,
    seventv,
    discord,
    cache,
    store,
    config_file: dir.join("config.toml"),
    file_config: FileConfig::default(),
    tokens: Some(OAuthTokens::ephemeral("tok")),
    ephemeral: false,
    redirect_port: None,
    preferred_guild: Some("111111111111111111".to_owned()),
    graphics_pref: GraphicsPreference::Auto,
    animations: true,
    token_backend: "memory".to_owned(),
    env: EnvSnapshot::default(),
  };
  let mut state = AppState::new(
    GraphicsPreference::Auto,
    protocol,
    true,
    "memory".to_owned(),
  );
  state.auth = AuthStatus::SignedIn;
  state.active_guild_id = Some("111111111111111111".to_owned());
  state.guilds = vec![SharedGuild {
    id: "111111111111111111".to_owned(),
    name: "Alpha".to_owned(),
    icon: None,
    administrator: true,
  }];
  Ok(LiveSession {
    ctx,
    state,
    msg_tx,
    watch_tx,
    watch_cancel: None,
    pending_oauth: None,
    oauth_cancel: None,
    preview_emote: None,
    anim_clock: AnimationClock::default(),
    quit: false,
  })
}

fn exercise_async_messages(live: &mut LiveSession) {
  assert!(apply_async_msg(live, AsyncMsg::LoginUrl("https://discord.com".to_owned())).is_empty());
  assert!(apply_async_msg(live, AsyncMsg::LoginOk(OAuthTokens::ephemeral("tok"))).is_empty());
  let guilds = live.state.guilds.clone();
  assert_eq!(apply_async_msg(live, AsyncMsg::Guilds(guilds)).len(), 1);
  let sample_page = CatalogPage {
    message: "ok".to_owned(),
    emotes: vec![CatalogEmote {
      name: "KEKW".to_owned(),
      source: "7TV".to_owned(),
      image: "/7tv-cdn/emote/e1/2x.webp".to_owned(),
      preview: None,
      animated: false,
      overlaying: false,
      tags: vec![],
      added: true,
      seven_tv_id: Some("e1".to_owned()),
      compose_token: None,
    }],
    can_manage_emotes: true,
    can_compose_discovery: false,
  };
  let epoch = live.state.begin_catalog_load();
  drop(apply_async_msg(
    live,
    AsyncMsg::Catalog {
      epoch,
      page: sample_page,
    },
  ));
  let disc = DiscoveryPage {
    page_count: 1,
    emotes: vec![DiscoveryEmote {
      id: "e1".to_owned(),
      name: "KEKW".to_owned(),
      image: "/7tv-cdn/emote/e1/2x.webp".to_owned(),
      preview: None,
      animated: false,
      overlay: false,
      tags: vec![],
    }],
  };
  drop(apply_async_msg(live, AsyncMsg::Discovery(disc)));
  exercise_async_settings_and_history(live);
}

fn exercise_async_settings_and_history(live: &mut LiveSession) {
  drop(apply_async_msg(
    live,
    AsyncMsg::Settings {
      border: "112233".to_owned(),
      voice: Some(VoiceSettingsResponse {
        voice: VoiceSettings::default(),
        channels: vec![],
      }),
      emotes: Some(EmoteSettingsResponse {
        seven_tv_set: None,
        allow_everyone: false,
        allowed_roles: vec![],
        roles: vec![],
      }),
    },
  ));
  drop(apply_async_msg(
    live,
    AsyncMsg::BorderSaved("ABCDEF".to_owned()),
  ));
  drop(apply_async_msg(
    live,
    AsyncMsg::VoiceSaved(VoiceSettings::default()),
  ));
  drop(apply_async_msg(
    live,
    AsyncMsg::EmoteSettingsSaved(GuildEmotesPayload::default()),
  ));
  let history = CatalogHistoryResponse {
    current_revision: 1,
    revisions: vec![CatalogRevision {
      revision: 1,
      recorded_at: 1,
      actor_id: None,
      edit: CatalogEdit::Baseline,
    }],
  };
  drop(apply_async_msg(live, AsyncMsg::History(history)));
  let preview = CatalogPreview {
    current_revision: 2,
    target_revision: 1,
    added: vec![],
    removed: vec![],
    updated: vec![],
    order_changed: false,
    current_settings: GuildEmotesPayload::default(),
    restored_settings: GuildEmotesPayload::default(),
  };
  drop(apply_async_msg(live, AsyncMsg::RestorePreview(preview)));
  assert_eq!(
    apply_async_msg(live, AsyncMsg::Restored("ok".to_owned())).len(),
    2
  );
  assert_eq!(
    apply_async_msg(live, AsyncMsg::EmoteMutated("ok".to_owned())).len(),
    1
  );
  assert!(live.state.sync.toggle_select("e1"));
  assert!(live.state.sync.toggle_select("e2"));
  let batch = AsyncMsg::BatchDone {
    action: EmoteAction::Add,
    results: vec![
      EmoteChange {
        emote_id: "e1".to_owned(),
        ok: true,
        message: "ok".to_owned(),
      },
      EmoteChange {
        emote_id: "e2".to_owned(),
        ok: false,
        message: "conflict".to_owned(),
      },
    ],
  };
  assert_eq!(apply_async_msg(live, batch).len(), 1);
  assert_eq!(live.state.selected_ids(), ["e2".to_owned()]);
  let all_ok_batch = AsyncMsg::BatchDone {
    action: EmoteAction::Add,
    results: vec![EmoteChange {
      emote_id: "e2".to_owned(),
      ok: true,
      message: "ok".to_owned(),
    }],
  };
  assert_eq!(apply_async_msg(live, all_ok_batch).len(), 1);
  assert!(live.state.selected_ids().is_empty());
  let decoded = AsyncMsg::PreviewDecoded {
    key: "e1".to_owned(),
    emote: sample_decoded(),
  };
  drop(apply_async_msg(live, decoded));
  let err_msg = AsyncMsg::Error {
    oauth_expired: true,
    message: "expired".to_owned(),
  };
  drop(apply_async_msg(live, err_msg));
  drop(super::api_err_msg(&ApiError::OAuthExpired(
    "exp".to_owned(),
  )));
}

#[tokio::test]
async fn cli_config_logout_and_tracing_helpers_work() -> Result<()> {
  init_tracing(false);
  init_tracing(true);
  let dir = tempdir()?;
  let paths = AppPaths {
    config_file: dir.path().join("config.toml"),
    config_dir: dir.path().to_path_buf(),
    cache_dir: dir.path().join("cache"),
  };
  let _store = default_token_store(&paths.config_dir, "acct");

  let mut out = Vec::new();
  handle_config_command(
    ConfigAction::Init {
      api_base_url: "https://botge.example.com".to_owned(),
      discord_app_id: "123456789012345678".to_owned(),
      redirect_port: Some(8080),
    },
    &paths,
    &mut out,
  )?;
  handle_config_command(
    ConfigAction::Set {
      key: "animations".to_owned(),
      value: "false".to_owned(),
    },
    &paths,
    &mut out,
  )?;
  handle_config_command(ConfigAction::Show, &paths, &mut out)?;
  assert!(String::from_utf8_lossy(&out).contains("animations"));
  assert!(
    handle_config_command(
      ConfigAction::Init {
        api_base_url: "https://botge.example.com".to_owned(),
        discord_app_id: "123456789012345678".to_owned(),
        redirect_port: Some(0),
      },
      &paths,
      &mut out,
    )
    .is_err()
  );

  let cli_unconfigured = Cli {
    config: Some(dir.path().join("missing.toml")),
    api_base_url: None,
    discord_app_id: None,
    redirect_port: None,
    graphics: None,
    no_animation: false,
    token: None,
    guild: None,
    command: Some(Command::Logout),
  };
  dispatch_cli(cli_unconfigured, &mut out).await?;

  let cli_cfg = Cli {
    config: Some(paths.config_file.clone()),
    api_base_url: None,
    discord_app_id: None,
    redirect_port: None,
    graphics: None,
    no_animation: false,
    token: None,
    guild: None,
    command: Some(Command::Logout),
  };
  handle_logout_command(&cli_cfg, &paths, &mut out).await?;
  Ok(())
}

#[tokio::test]
async fn exercises_event_loop_messages_effects_and_overlays() -> Result<()> {
  let (base, gql, discord_base, server) = spawn_mock_backend().await?;
  let dir = tempdir()?;
  let mut live = make_session(
    dir.path(),
    &base,
    &gql,
    &discord_base,
    GraphicsProtocol::HalfBlocks,
  )?;

  let png = sample_png_bytes();
  drop(live.ctx.cache.save_media("/7tv-cdn/emote/e1/2x.webp", &png));
  assert!(
    build_halfblocks(
      Some(&sample_decoded()),
      &live.anim_clock,
      GraphicsProtocol::HalfBlocks
    )
    .is_some()
  );
  assert!(
    build_halfblocks(
      Some(&sample_decoded()),
      &live.anim_clock,
      GraphicsProtocol::Kitty
    )
    .is_none()
  );

  let mut driver = MockDriver::new(vec![None, Some(press_event(KeyCode::Char('q')))])?;
  live.preview_emote = Some(sample_decoded());
  live.state.graphics_protocol = GraphicsProtocol::Kitty;
  emit_native_preview(&mut driver, &live, Rect::new(0, 0, 10, 5))?;
  live.state.graphics_protocol = GraphicsProtocol::Sixel;
  emit_native_preview(&mut driver, &live, Rect::new(0, 0, 10, 5))?;
  live.state.graphics_protocol = GraphicsProtocol::HalfBlocks;
  emit_native_preview(&mut driver, &live, Rect::new(0, 0, 10, 5))?;
  assert_eq!(driver.overlays.len(), 2);

  exercise_async_messages(&mut live);
  let effects = all_sample_effects();
  dispatch_effects(&mut live, effects).await;

  live.ctx.tokens = Some(OAuthTokens {
    access_token: zeroize::Zeroizing::new("old".to_owned()),
    refresh_token: Some(zeroize::Zeroizing::new("ref".to_owned())),
    expires_at: 0,
    scope: "identify".to_owned(),
  });
  assert_eq!(live.ensure_token().await.as_deref(), Some("fresh-tok"));

  live.pending_oauth = Some((
    PkcePair::generate()?,
    Url::parse("http://127.0.0.1:9999/callback")?,
  ));
  live.spawn_submit_callback("not-a-url".to_owned());
  dispatch_effects(&mut live, vec![Effect::Logout, Effect::Quit]).await;
  assert!(live.quit);
  assert_eq!(live.state.section, Section::Catalog);

  let ctx = make_session(
    dir.path(),
    &base,
    &gql,
    &discord_base,
    GraphicsProtocol::HalfBlocks,
  )?
  .ctx;
  let mut session_driver = MockDriver::new(vec![None, Some(press_event(KeyCode::Char('q')))])?;
  run_tui_session(ctx, &mut session_driver).await?;
  assert!(session_driver.entered && session_driver.exited);

  server.abort();
  Ok(())
}

#[tokio::test]
async fn exercises_cli_context_login_driver_and_spawn_completion() -> Result<()> {
  let (base, gql, discord_base, server) = spawn_mock_backend().await?;
  let dir = tempdir()?;
  let paths = AppPaths {
    config_file: dir.path().join("config.toml"),
    config_dir: dir.path().to_path_buf(),
    cache_dir: dir.path().join("cache"),
  };
  let cli = Cli {
    config: Some(paths.config_file.clone()),
    api_base_url: Some(base.clone()),
    discord_app_id: Some("123456789012345678".to_owned()),
    redirect_port: Some(8080),
    graphics: None,
    no_animation: false,
    token: Some("ephem-tok".to_owned()),
    guild: None,
    command: None,
  };
  let ctx_eph = super::build_session_context(&cli, paths.clone())?;
  assert!(ctx_eph.ephemeral);
  let mut cli_no_tok = cli;
  cli_no_tok.token = None;
  let ctx_stored = super::build_session_context(&cli_no_tok, paths.clone())?;
  assert!(!ctx_stored.ephemeral);

  // Test headless CLI login by reading the generated state out of the printed URL.
  let discord = DiscordOAuth::with_endpoints(
    "123456789012345678",
    Url::parse(&format!("{discord_base}/authorize"))?,
    Url::parse(&format!("{discord_base}/token"))?,
    Url::parse(&format!("{discord_base}/revoke"))?,
  )?;
  let store = MemoryTokenStore::new(None);
  let mut out = Vec::new();
  let mut bad_in = std::io::Cursor::new(b"not-a-url\n");
  assert!(
    super::perform_cli_login(&discord, &store, None, true, &mut bad_in, &mut out)
      .await
      .is_err()
  );

  // Test CrosstermDriver over an in-memory writer (no PTY needed).
  let mut driver = super::CrosstermDriver::with_writer(Vec::<u8>::new())?;
  let empty_state = AppState::new(
    GraphicsPreference::Auto,
    GraphicsProtocol::HalfBlocks,
    true,
    "memory".to_owned(),
  );
  let _layout = driver.draw(&empty_state, None)?;
  driver.emit_overlay(0, 0, "SEQ")?;
  driver.clear_overlay()?;
  driver.exit()?;

  // Drain real completed spawn_* messages (both Ok and non-admin/Err paths).
  let (msg_tx, mut msg_rx) = mpsc::unbounded_channel();
  let mut live = make_session(
    dir.path(),
    &base,
    &gql,
    &discord_base,
    GraphicsProtocol::HalfBlocks,
  )?;
  live.msg_tx = msg_tx;
  let png = sample_png_bytes();
  drop(live.ctx.cache.save_media("/7tv-cdn/emote/e1/2x.webp", &png));
  let mut effects = all_sample_effects();
  effects.push(Effect::RefreshCatalog);
  dispatch_effects(&mut live, effects).await;
  // Also hit non-admin settings branch and active_target None branch.
  if let Some(first) = live.state.guilds.first_mut() {
    first.administrator = false;
  }
  live.spawn_load_settings();
  let saved_guild = live.state.active_guild_id.take();
  live.spawn_load_history();
  live.spawn_single_emote("e1".to_owned(), EmoteAction::Add);
  live.spawn_batch_emotes(EmoteAction::Add, vec!["e1".to_owned()]);
  live.spawn_save_border("112233".to_owned());
  live.spawn_save_voice(VoiceSettings::default());
  live.spawn_save_emotes(GuildEmotesPayload::default());
  live.spawn_preview_restore(1);
  live.spawn_restore_catalog(1, 2);
  live.state.active_guild_id = saved_guild;

  // Send an error through send_api_result directly.
  LiveSession::send_api_result::<()>(
    &live.msg_tx,
    Err(ApiError::Unavailable("down".to_owned())),
    |()| AsyncMsg::EmoteMutated(String::new()),
  );
  tokio::time::sleep(Duration::from_millis(200)).await;
  let mut received = 0_usize;
  while msg_rx.try_recv().is_ok() {
    received += 1;
  }
  assert!(received >= 10);

  live.cancel_oauth();
  live.stop_watch();
  server.abort();
  Ok(())
}

#[tokio::test]
async fn exercises_loop_watch_preview_and_callback_flows() -> Result<()> {
  let (base, gql, discord_base, server) = spawn_mock_backend().await?;
  let dir = tempdir()?;

  // Signed-out run_tui_session hits !has_tokens and quits cleanly.
  let mut signed_out = make_session(
    dir.path(),
    &base,
    &gql,
    &discord_base,
    GraphicsProtocol::HalfBlocks,
  )?
  .ctx;
  signed_out.tokens = None;
  let mut d_out = MockDriver::new(vec![Some(press_event(KeyCode::Char('q')))])?;
  run_tui_session(signed_out, &mut d_out).await?;

  // Full run_tui_session receiving Guilds -> Catalog -> preview_rect + watch update + Quit.
  let ctx = make_session(
    dir.path(),
    &base,
    &gql,
    &discord_base,
    GraphicsProtocol::HalfBlocks,
  )?
  .ctx;
  ctx.cache.save_snapshot(
    "111111111111111111",
    &CatalogPage {
      message: "cached".to_owned(),
      emotes: vec![CatalogEmote {
        name: "KEKW".to_owned(),
        source: "7TV".to_owned(),
        image: "/7tv-cdn/emote/e1/2x.webp".to_owned(),
        preview: None,
        animated: false,
        overlaying: false,
        tags: vec![],
        added: true,
        seven_tv_id: Some("e1".to_owned()),
        compose_token: None,
      }],
      can_manage_emotes: true,
      can_compose_discovery: false,
    },
  )?;
  drop(
    ctx
      .cache
      .save_media("/7tv-cdn/emote/e1/2x.webp", &sample_png_bytes()),
  );
  let mut d_live = MockDriver::new(vec![
    None,
    None,
    None,
    Some(press_event(KeyCode::Char('q'))),
  ])?;
  run_tui_session(ctx, &mut d_live).await?;

  // Headless spawn_login loopback callback exchange via real TCP client.
  let (msg_tx, mut msg_rx) = mpsc::unbounded_channel();
  let mut live = make_session(
    dir.path(),
    &base,
    &gql,
    &discord_base,
    GraphicsProtocol::HalfBlocks,
  )?;
  live.msg_tx = msg_tx;
  live.spawn_login(true);
  let mut login_url = None;
  for _ in 0..40 {
    if let Ok(AsyncMsg::LoginUrl(url)) = msg_rx.try_recv() {
      login_url = Some(url);
      break;
    }
    tokio::time::sleep(Duration::from_millis(10)).await;
  }
  if let Some(raw) = login_url
    && let Ok(parsed) = Url::parse(&raw)
  {
    let redir = parsed
      .query_pairs()
      .find(|(k, _)| k == "redirect_uri")
      .map(|(_, v)| v.into_owned());
    let state = parsed
      .query_pairs()
      .find(|(k, _)| k == "state")
      .map(|(_, v)| v.into_owned());
    if let (Some(redir_s), Some(st)) = (redir, state) {
      let redir_url = Url::parse(&redir_s)?;
      let port = redir_url.port().unwrap_or(0);
      let mut stream = tokio::net::TcpStream::connect(("127.0.0.1", port)).await?;
      let req = format!("GET /callback?code=ok&state={st} HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n");
      stream.write_all(req.as_bytes()).await?;
      drop(live.pending_oauth.take());
      let mut out = Vec::new();
      let mut reader = std::io::Cursor::new(format!("{redir_s}?code=ok&state={st}\n"));
      let store = MemoryTokenStore::new(None);
      let res =
        super::perform_cli_login(&live.ctx.discord, &store, None, true, &mut reader, &mut out);
      drop(res.await);
    }
  }
  tokio::time::sleep(Duration::from_millis(80)).await;
  server.abort();
  Ok(())
}

async fn init_and_logout_saved_token(dir: &std::path::Path, base: &str) -> Result<()> {
  let paths = AppPaths {
    config_file: dir.join("config.toml"),
    config_dir: dir.to_path_buf(),
    cache_dir: dir.join("cache"),
  };
  let mut out = Vec::new();
  handle_config_command(
    ConfigAction::Init {
      api_base_url: base.to_owned(),
      discord_app_id: "123456789012345678".to_owned(),
      redirect_port: None,
    },
    &paths,
    &mut out,
  )?;
  let store = default_token_store(&paths.config_dir, &format!("{base}:123456789012345678"));
  drop(store.save(&OAuthTokens::ephemeral("tok")));
  let cli = Cli {
    config: Some(paths.config_file.clone()),
    api_base_url: None,
    discord_app_id: None,
    redirect_port: None,
    graphics: None,
    no_animation: false,
    token: None,
    guild: None,
    command: Some(Command::Logout),
  };
  handle_logout_command(&cli, &paths, &mut out).await
}

#[tokio::test]
async fn exercises_guard_none_ephemeral_and_error_branches() -> Result<()> {
  let (base, gql, discord_base, server) = spawn_mock_backend().await?;
  let dir = tempdir()?;
  init_and_logout_saved_token(dir.path(), &base).await?;

  // Exercise None / ephemeral / empty-frame / non-expired / bad-media branches.
  let mut live = make_session(
    dir.path(),
    &base,
    &gql,
    &discord_base,
    GraphicsProtocol::Kitty,
  )?;
  let mut driver = MockDriver::new(vec![])?;
  emit_native_preview(&mut driver, &live, Rect::new(0, 0, 8, 4))?;
  live.preview_emote = Some(DecodedEmote {
    width: 2,
    height: 2,
    frames: vec![],
  });
  emit_native_preview(&mut driver, &live, Rect::new(0, 0, 8, 4))?;
  live.state.graphics_protocol = GraphicsProtocol::None;
  live.spawn_fetch_preview("/7tv-cdn/bad".to_owned(), "k".to_owned(), false);
  live.state.graphics_protocol = GraphicsProtocol::HalfBlocks;
  live.state.animations = false;
  live.spawn_fetch_preview("/not-cdn/bad".to_owned(), "k".to_owned(), false);
  drop(
    live
      .ctx
      .cache
      .save_media("/7tv-cdn/corrupt.png", b"not-an-image"),
  );
  live.spawn_fetch_preview("/7tv-cdn/corrupt.png".to_owned(), "k".to_owned(), false);

  live.ctx.ephemeral = true;
  drop(apply_async_msg(
    &mut live,
    AsyncMsg::LoginOk(OAuthTokens::ephemeral("t")),
  ));
  drop(apply_async_msg(
    &mut live,
    AsyncMsg::Error {
      oauth_expired: false,
      message: "boom".to_owned(),
    },
  ));
  drop(super::apply_settings_msg(
    &mut live,
    "000000".to_owned(),
    None,
    None,
  ));
  assert!(live.ensure_token().await.is_some());
  live.ctx.ephemeral = false;
  live.ctx.tokens = Some(OAuthTokens {
    access_token: zeroize::Zeroizing::new("old".to_owned()),
    refresh_token: None,
    expires_at: 0,
    scope: "identify".to_owned(),
  });
  assert!(live.ensure_token().await.is_some());
  live.ctx.tokens = Some(OAuthTokens::ephemeral("tok"));
  live.ctx.ephemeral = true;
  live.do_logout().await;
  live.do_logout().await;
  live.state.active_guild_id = None;
  dispatch_effects(&mut live, vec![Effect::RefreshCatalog]).await;
  live.start_watch("111".to_owned());
  live.spawn_load_guilds();
  live.spawn_refresh_catalog("111".to_owned(), 1);
  live.spawn_load_settings();
  // Trigger spawn_submit_callback success path against loopback token endpoint.
  let pkce = PkcePair::generate()?;
  let redir = Url::parse("http://127.0.0.1:8123/callback")?;
  let cb = format!(
    "http://127.0.0.1:8123/callback?code=ok&state={}",
    pkce.state()
  );
  live.pending_oauth = Some((pkce, redir));
  live.spawn_submit_callback(cb);
  tokio::time::sleep(Duration::from_millis(80)).await;
  server.abort();
  Ok(())
}

#[tokio::test]
async fn exercises_deterministic_event_loop_cancel_and_http_errors() -> Result<()> {
  let (base, gql, discord_base, server) = spawn_mock_backend().await?;
  let dir = tempdir()?;
  let (msg_tx, mut msg_rx) = mpsc::unbounded_channel();
  let (watch_tx, mut watch_rx) = mpsc::unbounded_channel();
  let mut live = make_session(
    dir.path(),
    &base,
    &gql,
    &discord_base,
    GraphicsProtocol::HalfBlocks,
  )?;
  live.msg_tx = msg_tx.clone();
  live.watch_tx = watch_tx.clone();
  live.preview_emote = Some(sample_decoded());

  // Deterministically exercise msg_rx, watch_rx, preview_rect, anim_clock.tick, and key Quit.
  let cached_page = CatalogPage {
    message: "cached".to_owned(),
    emotes: vec![CatalogEmote {
      name: "KEKW".to_owned(),
      source: "7TV".to_owned(),
      image: "/7tv-cdn/emote/e1/2x.webp".to_owned(),
      preview: None,
      animated: false,
      overlaying: false,
      tags: vec![],
      added: true,
      seven_tv_id: Some("e1".to_owned()),
      compose_token: None,
    }],
    can_manage_emotes: true,
    can_compose_discovery: false,
  };
  live
    .ctx
    .cache
    .save_snapshot("111111111111111111", &cached_page)?;
  dispatch_effects(
    &mut live,
    vec![Effect::SelectGuild("111111111111111111".to_owned())],
  )
  .await;
  let epoch = live.state.begin_catalog_load();
  drop(msg_tx.send(AsyncMsg::Catalog {
    epoch,
    page: cached_page,
  }));
  drop(watch_tx.send(crate::watch::WatchUpdate::Live));
  let mut driver = MockDriver::new(vec![None, Some(press_event(KeyCode::Char('q')))])?;
  super::run_event_loop(&mut live, &mut driver, &mut msg_rx, &mut watch_rx).await?;
  assert!(live.quit);

  // Exercise cancelled spawn_login Err branch cleanly.
  live.spawn_login(true);
  tokio::time::sleep(Duration::from_millis(20)).await;
  live.cancel_oauth();
  tokio::time::sleep(Duration::from_millis(40)).await;
  while msg_rx.try_recv().is_ok() {}

  // Exercise CrosstermDriver::exit when entered == true without enabling raw mode.
  let mut buf_driver = super::CrosstermDriver::with_writer(Vec::<u8>::new())?;
  buf_driver.entered = true;
  buf_driver.exit()?;

  // Exercise dispatch_cli_with_io Login and None error arms (missing config).
  let mut out = Vec::new();
  let mut reader = std::io::Cursor::new(b"\n");
  for cmd in [Some(Command::Login { headless: true }), None] {
    let cli = Cli {
      config: Some(dir.path().join("missing.toml")),
      api_base_url: None,
      discord_app_id: None,
      redirect_port: None,
      graphics: None,
      no_animation: false,
      token: None,
      guild: None,
      command: cmd,
    };
    assert!(
      super::dispatch_cli_with_io(cli, &mut reader, &mut out)
        .await
        .is_err()
    );
  }

  // Exercise HTTP 500 border read error and cache-miss download error.
  let err_app = Router::new().fallback(|| async { axum::http::StatusCode::INTERNAL_SERVER_ERROR });
  let listener = TcpListener::bind(("127.0.0.1", 0)).await?;
  let err_base = format!("http://{}", listener.local_addr()?);
  let err_srv = tokio::spawn(async move {
    drop(axum::serve(listener, err_app).await);
  });
  let err_live = make_session(
    dir.path(),
    &err_base,
    &format!("{err_base}/gql"),
    &format!("{err_base}/discord"),
    GraphicsProtocol::HalfBlocks,
  )?;
  err_live.spawn_load_settings();
  err_live.spawn_fetch_preview("/7tv-cdn/miss/2x.png".to_owned(), "miss".to_owned(), false);
  tokio::time::sleep(Duration::from_millis(80)).await;
  err_srv.abort();
  server.abort();
  Ok(())
}

#[tokio::test]
async fn exercises_login_dispatch_refresh_error_and_config_writer() -> Result<()> {
  let (base, gql, discord_base, server) = spawn_mock_backend().await?;
  let dir = tempdir()?;
  let paths = AppPaths {
    config_file: dir.path().join("config.toml"),
    config_dir: dir.path().to_path_buf(),
    cache_dir: dir.path().join("cache"),
  };
  let mut out = Vec::new();
  handle_config_command(ConfigAction::Show, &paths, &mut out)?;
  handle_config_command(
    ConfigAction::Init {
      api_base_url: base.clone(),
      discord_app_id: "123456789012345678".to_owned(),
      redirect_port: None,
    },
    &paths,
    &mut out,
  )?;

  // Valid config through dispatch_cli_with_io Command::Login { headless: true }.
  let login_cli = Cli {
    config: Some(paths.config_file.clone()),
    api_base_url: None,
    discord_app_id: None,
    redirect_port: None,
    graphics: None,
    no_animation: false,
    token: None,
    guild: None,
    command: Some(Command::Login { headless: true }),
  };
  let mut bad_reader = std::io::Cursor::new(b"not-a-url\n");
  assert!(
    super::dispatch_cli_with_io(login_cli, &mut bad_reader, &mut out)
      .await
      .is_err()
  );

  // Full headless login using a loopback redirect URI shared via Arc<Mutex<Vec<u8>>>.
  let shared = Arc::new(std::sync::Mutex::new(Vec::<u8>::new()));
  let mut writer = SharedWriter(Arc::clone(&shared));
  let mut reader = SharedReader(Arc::clone(&shared));
  let discord = DiscordOAuth::with_endpoints(
    "123456789012345678",
    Url::parse(&format!("{discord_base}/authorize"))?,
    Url::parse(&format!("{discord_base}/token"))?,
    Url::parse(&format!("{discord_base}/revoke"))?,
  )?;
  let store = MemoryTokenStore::new(None);
  super::perform_cli_login(&discord, &store, None, true, &mut reader, &mut writer).await?;
  assert!(store.load()?.is_some());

  // run_event_loop with animations = false and ensure_token failing refresh endpoint.
  let (msg_tx, mut msg_rx) = mpsc::unbounded_channel();
  let (_watch_tx, mut watch_rx) = mpsc::unbounded_channel();
  let err_app = Router::new().fallback(|| async { axum::http::StatusCode::INTERNAL_SERVER_ERROR });
  let listener = TcpListener::bind(("127.0.0.1", 0)).await?;
  let err_base = format!("http://{}", listener.local_addr()?);
  let err_srv = tokio::spawn(async move {
    drop(axum::serve(listener, err_app).await);
  });
  let mut live = make_session(
    dir.path(),
    &err_base,
    &gql,
    &format!("{err_base}/discord"),
    GraphicsProtocol::HalfBlocks,
  )?;
  live.state.animations = false;
  live.ctx.tokens = Some(OAuthTokens {
    access_token: zeroize::Zeroizing::new("old".to_owned()),
    refresh_token: Some(zeroize::Zeroizing::new("ref".to_owned())),
    expires_at: 0,
    scope: "identify".to_owned(),
  });
  assert_eq!(live.ensure_token().await.as_deref(), Some("old"));
  let mut driver = MockDriver::new(vec![None, Some(press_event(KeyCode::Char('q')))])?;
  drop(msg_tx.send(AsyncMsg::BorderSaved("112233".to_owned())));
  super::run_event_loop(&mut live, &mut driver, &mut msg_rx, &mut watch_rx).await?;
  err_srv.abort();
  server.abort();
  Ok(())
}

#[tokio::test]
async fn exercises_preview_download_and_config_write_errors() -> Result<()> {
  let (base, gql, discord_base, server) = spawn_mock_backend().await?;
  let dir = tempdir()?;
  let paths = AppPaths {
    config_file: dir.path().join("config.toml"),
    config_dir: dir.path().to_path_buf(),
    cache_dir: dir.path().join("cache"),
  };
  let mut live = make_session(
    dir.path(),
    &base,
    &gql,
    &discord_base,
    GraphicsProtocol::HalfBlocks,
  )?;

  let png_app = Router::new()
    .route(
      "/ok.png",
      get(|| async { (axum::http::StatusCode::OK, sample_png_bytes()) }),
    )
    .fallback(|| async { axum::http::StatusCode::INTERNAL_SERVER_ERROR });
  let png_listener = TcpListener::bind(("127.0.0.1", 0)).await?;
  let png_base = format!("http://{}", png_listener.local_addr()?);
  let png_srv = tokio::spawn(async move {
    drop(axum::serve(png_listener, png_app).await);
  });
  let cache = DiskCache::new(dir.path().join("prev_cache"), 1024 * 1024);
  assert!(
    super::fetch_preview_decoded(
      &cache,
      &live.ctx.seventv,
      "/ok.png",
      Some(Url::parse(&format!("{png_base}/ok.png"))?),
      false,
    )
    .await
    .is_some()
  );
  assert!(
    super::fetch_preview_decoded(
      &cache,
      &live.ctx.seventv,
      "/fail.png",
      Some(Url::parse(&format!("{png_base}/fail.png"))?),
      false,
    )
    .await
    .is_none()
  );
  assert!(
    super::fetch_preview_decoded(&cache, &live.ctx.seventv, "/none.png", None, false)
      .await
      .is_none()
  );
  let mut fail_out = FailWriter;
  assert_config_errors(&base, &paths, dir.path(), &mut fail_out);
  let (msg_tx, mut msg_rx) = mpsc::unbounded_channel();
  live.msg_tx = msg_tx;
  drop(
    live
      .ctx
      .cache
      .save_media("/7tv-cdn/hit.png", &sample_png_bytes()),
  );
  live.spawn_fetch_preview("/7tv-cdn/hit.png".to_owned(), "hit".to_owned(), false);
  live.spawn_single_emote("e1".to_owned(), EmoteAction::Add);
  live.spawn_single_emote("e1".to_owned(), EmoteAction::Remove);
  live.spawn_load_guilds();
  let mem_store = MemoryTokenStore::new(Some(OAuthTokens::ephemeral("tok")));
  let mut ok_out = Vec::new();
  super::logout_with_store(&mem_store, Some(&live.ctx.discord), &mut ok_out).await?;
  assert!(
    super::logout_with_store(&mem_store, None, &mut fail_out)
      .await
      .is_err()
  );
  assert_io_error_paths(dir.path(), &paths, &live.ctx.discord, &mem_store).await?;
  for _ in 0..4 {
    drop(tokio::time::timeout(Duration::from_secs(2), msg_rx.recv()).await);
  }
  png_srv.abort();
  server.abort();
  Ok(())
}

async fn assert_io_error_paths(
  dir: &std::path::Path,
  paths: &AppPaths,
  discord: &DiscordOAuth,
  mem_store: &MemoryTokenStore,
) -> Result<()> {
  let mut fail_out = FailWriter;
  let unconfigured = Cli {
    config: Some(dir.join("missing.toml")),
    api_base_url: None,
    discord_app_id: None,
    redirect_port: None,
    graphics: None,
    no_animation: false,
    token: None,
    guild: None,
    command: Some(Command::Logout),
  };
  let empty_paths = AppPaths {
    config_file: dir.join("missing.toml"),
    config_dir: dir.to_path_buf(),
    cache_dir: dir.join("cache"),
  };
  assert!(
    handle_logout_command(&unconfigured, &empty_paths, &mut fail_out)
      .await
      .is_err()
  );
  let bad_cfg_paths = AppPaths {
    config_file: dir.to_path_buf(),
    config_dir: dir.to_path_buf(),
    cache_dir: dir.join("cache"),
  };
  assert!(
    handle_logout_command(&unconfigured, &bad_cfg_paths, &mut Vec::new())
      .await
      .is_err()
  );
  assert!(
    handle_logout_command(&unconfigured, paths, &mut fail_out)
      .await
      .is_err()
  );

  let tok_dir = dir.join("tok_dir");
  std::fs::create_dir_all(tok_dir.join(crate::auth::FALLBACK_TOKEN_FILE))?;
  let dir_paths = AppPaths {
    config_file: tok_dir.join("missing.toml"),
    config_dir: tok_dir,
    cache_dir: dir.join("cache"),
  };
  assert!(
    handle_logout_command(&unconfigured, &dir_paths, &mut Vec::new())
      .await
      .is_err()
  );

  let mut fail_driver = super::CrosstermDriver::with_writer(FailWriter)?;
  assert!(fail_driver.emit_overlay(0, 0, "SEQ").is_err());
  assert!(fail_driver.clear_overlay().is_err());

  let mut reader = std::io::Cursor::new(b"\n");
  assert!(
    super::perform_cli_login(discord, mem_store, None, true, &mut reader, &mut fail_out)
      .await
      .is_err()
  );
  Ok(())
}

struct FailWriter;
impl std::io::Write for FailWriter {
  fn write(&mut self, _buf: &[u8]) -> std::io::Result<usize> {
    Err(std::io::Error::other("write failed"))
  }
  fn flush(&mut self) -> std::io::Result<()> {
    Err(std::io::Error::other("flush failed"))
  }
}

fn assert_config_errors(
  base: &str,
  paths: &AppPaths,
  dir: &std::path::Path,
  fail_out: &mut FailWriter,
) {
  for action in [
    ConfigAction::Show,
    ConfigAction::Init {
      api_base_url: base.to_owned(),
      discord_app_id: "123456789012345678".to_owned(),
      redirect_port: None,
    },
    ConfigAction::Set {
      key: "animations".to_owned(),
      value: "true".to_owned(),
    },
  ] {
    assert!(handle_config_command(action, paths, fail_out).is_err());
  }
  let dir_paths = AppPaths {
    config_file: dir.to_path_buf(),
    config_dir: dir.to_path_buf(),
    cache_dir: dir.join("cache"),
  };
  assert!(handle_config_command(ConfigAction::Show, &dir_paths, &mut Vec::new()).is_err());
  assert!(
    handle_config_command(
      ConfigAction::Set {
        key: "animations".to_owned(),
        value: "true".to_owned()
      },
      &dir_paths,
      &mut Vec::new()
    )
    .is_err()
  );
  assert!(
    handle_config_command(
      ConfigAction::Init {
        api_base_url: "bad-url".to_owned(),
        discord_app_id: "123456789012345678".to_owned(),
        redirect_port: None,
      },
      paths,
      &mut Vec::new(),
    )
    .is_err()
  );
  assert!(
    handle_config_command(
      ConfigAction::Init {
        api_base_url: base.to_owned(),
        discord_app_id: "bad".to_owned(),
        redirect_port: None,
      },
      paths,
      &mut Vec::new(),
    )
    .is_err()
  );
}

struct SharedWriter(Arc<std::sync::Mutex<Vec<u8>>>);
impl std::io::Write for SharedWriter {
  fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
    if let Ok(mut guard) = self.0.lock() {
      guard.extend_from_slice(buf);
    }
    Ok(buf.len())
  }
  fn flush(&mut self) -> std::io::Result<()> {
    Ok(())
  }
}

struct SharedReader(Arc<std::sync::Mutex<Vec<u8>>>);
impl std::io::Read for SharedReader {
  fn read(&mut self, _buf: &mut [u8]) -> std::io::Result<usize> {
    Ok(0)
  }
}
impl std::io::BufRead for SharedReader {
  fn fill_buf(&mut self) -> std::io::Result<&[u8]> {
    Ok(&[])
  }
  fn consume(&mut self, _amt: usize) {}
  fn read_line(&mut self, buf: &mut String) -> std::io::Result<usize> {
    let text = self
      .0
      .lock()
      .map_or_default(|guard| String::from_utf8_lossy(&guard).into_owned());
    if let Some(url_str) = text.split_whitespace().find(|tok| tok.starts_with("http"))
      && let Ok(parsed) = Url::parse(url_str)
    {
      let redir = parsed
        .query_pairs()
        .find(|(k, _)| k == "redirect_uri")
        .map_or_default(|(_, v)| v.into_owned());
      let state = parsed
        .query_pairs()
        .find(|(k, _)| k == "state")
        .map_or_default(|(_, v)| v.into_owned());
      let line = format!("{redir}?code=ok&state={state}\n");
      buf.push_str(&line);
      return Ok(line.len());
    }
    Ok(0)
  }
}

fn all_sample_effects() -> Vec<Effect> {
  vec![
    Effect::SelectGuild("111111111111111111".to_owned()),
    Effect::RefreshCatalog,
    Effect::FetchDiscovery {
      mode: crate::wire::DiscoveryMode::Trending,
      page: 1,
      filter: crate::wire::EmoteFilter::default(),
    },
    Effect::AddEmote("e1".to_owned()),
    Effect::RemoveEmote("e1".to_owned()),
    Effect::BatchEmotes {
      action: EmoteAction::Add,
      ids: vec!["e1".to_owned()],
    },
    Effect::LoadSettings,
    Effect::SaveBorder("112233".to_owned()),
    Effect::SaveVoice(VoiceSettings::default()),
    Effect::SaveEmoteSettings(GuildEmotesPayload::default()),
    Effect::LoadHistory,
    Effect::PreviewRestore(1),
    Effect::ConfirmRestore {
      revision: 1,
      expected_revision: 2,
    },
    Effect::FetchPreview {
      path: "/7tv-cdn/emote/e1/2x.webp".to_owned(),
      key: "e1".to_owned(),
      animated: false,
    },
    Effect::ClearCache,
    Effect::SavePrefs {
      graphics: GraphicsPreference::Halfblocks,
      animations: false,
    },
    Effect::SubmitCallback("http://127.0.0.1/callback".to_owned()),
    Effect::StartLogin { headless: true },
  ]
}

struct FailingDriver {
  fail_on: &'static str,
}

impl TerminalDriver for FailingDriver {
  fn enter(&mut self) -> Result<()> {
    if self.fail_on == "enter" {
      anyhow::bail!("enter failed");
    }
    Ok(())
  }
  fn exit(&mut self) -> Result<()> {
    Ok(())
  }
  fn poll_event(&mut self, _timeout: Duration) -> Result<Option<Event>> {
    if self.fail_on == "poll" {
      anyhow::bail!("poll failed");
    }
    Ok(Some(press_event(KeyCode::Char('q'))))
  }
  fn draw(&mut self, _state: &AppState, _preview: Option<&HalfBlockGrid>) -> Result<UiLayout> {
    if self.fail_on == "draw" {
      anyhow::bail!("draw failed");
    }
    Ok(UiLayout {
      preview_rect: Some(Rect::new(0, 0, 8, 4)),
    })
  }
  fn emit_overlay(&mut self, _col: u16, _row: u16, _sequence: &str) -> Result<()> {
    if self.fail_on == "overlay" {
      anyhow::bail!("overlay failed");
    }
    Ok(())
  }
  fn clear_overlay(&mut self) -> Result<()> {
    Ok(())
  }
}

struct FailAfterWriter {
  fail_on: Option<&'static str>,
  fail_flush: bool,
}

impl std::io::Write for FailAfterWriter {
  fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
    if let Some(needle) = self.fail_on
      && String::from_utf8_lossy(buf).contains(needle)
    {
      return Err(std::io::Error::other("write failed"));
    }
    Ok(buf.len())
  }
  fn flush(&mut self) -> std::io::Result<()> {
    if self.fail_flush {
      return Err(std::io::Error::other("flush failed"));
    }
    Ok(())
  }
}

struct FailReader;
impl std::io::Read for FailReader {
  fn read(&mut self, _buf: &mut [u8]) -> std::io::Result<usize> {
    Err(std::io::Error::other("read failed"))
  }
}
impl std::io::BufRead for FailReader {
  fn fill_buf(&mut self) -> std::io::Result<&[u8]> {
    Err(std::io::Error::other("read failed"))
  }
  fn consume(&mut self, _amt: usize) {}
  fn read_line(&mut self, _buf: &mut String) -> std::io::Result<usize> {
    Err(std::io::Error::other("read_line failed"))
  }
}

#[derive(Debug)]
struct FailTokenStore;
impl crate::auth::TokenStore for FailTokenStore {
  fn backend_name(&self) -> &'static str {
    "failing-store"
  }
  fn load(&self) -> Result<Option<OAuthTokens>, crate::auth::StoreError> {
    Ok(None)
  }
  fn save(&self, _tokens: &OAuthTokens) -> Result<(), crate::auth::StoreError> {
    Err(crate::auth::StoreError::Failed("save failed".to_owned()))
  }
  fn clear(&self) -> Result<(), crate::auth::StoreError> {
    Err(crate::auth::StoreError::Failed("clear failed".to_owned()))
  }
}

#[tokio::test]
async fn exercises_remaining_runtime_error_and_driver_branches() -> Result<()> {
  let (base, gql, discord_base, server) = spawn_mock_backend().await?;
  let dir = tempdir()?;
  let mut live = make_session(
    dir.path(),
    &base,
    &gql,
    &discord_base,
    GraphicsProtocol::Kitty,
  )?;

  // Missing token and empty frame guards.
  live.ctx.tokens = None;
  assert!(live.ensure_token().await.is_none());
  let empty_emote = DecodedEmote {
    width: 2,
    height: 2,
    frames: vec![],
  };
  assert!(
    build_halfblocks(
      Some(&empty_emote),
      &live.anim_clock,
      GraphicsProtocol::HalfBlocks
    )
    .is_none()
  );

  // FailingDriver covers enter/draw/overlay/poll error propagation in run_tui_session/run_event_loop.
  live.preview_emote = Some(sample_decoded());
  for fail_on in ["enter", "draw", "overlay", "poll"] {
    let (msg_tx, mut msg_rx) = mpsc::unbounded_channel();
    let (_watch_tx, mut watch_rx) = mpsc::unbounded_channel();
    live.msg_tx = msg_tx;
    let mut drv = FailingDriver { fail_on };
    if fail_on == "enter" {
      let ctx = make_session(
        dir.path(),
        &base,
        &gql,
        &discord_base,
        GraphicsProtocol::Kitty,
      )?
      .ctx;
      assert!(run_tui_session(ctx, &mut drv).await.is_err());
    } else {
      assert!(
        super::run_event_loop(&mut live, &mut drv, &mut msg_rx, &mut watch_rx)
          .await
          .is_err()
      );
    }
  }

  // Emit overlay with zero-size rect produces empty sequence? Also hit flush/write failure arms.
  let mut second_write_fail = super::CrosstermDriver::with_writer(FailAfterWriter {
    fail_on: Some("SEQ"),
    fail_flush: false,
  })?;
  assert!(second_write_fail.emit_overlay(1, 1, "SEQ").is_err());
  let mut flush_fail = super::CrosstermDriver::with_writer(FailAfterWriter {
    fail_on: None,
    fail_flush: true,
  })?;
  assert!(flush_fail.emit_overlay(1, 1, "SEQ").is_err());
  assert!(flush_fail.clear_overlay().is_err());
  // Zero-size decoded frame produces empty native preview sequence (false branch of `!seq.is_empty()`).
  live.preview_emote = Some(DecodedEmote {
    width: 0,
    height: 0,
    frames: vec![EmoteFrame {
      rgba: vec![],
      delay_ms: 40,
    }],
  });
  let mut noop_drv = FailingDriver { fail_on: "none" };
  emit_native_preview(&mut noop_drv, &live, Rect::new(0, 0, 0, 0))?;

  exercise_cli_and_callback_error_branches(dir.path(), &base, &gql, &discord_base).await?;
  server.abort();
  Ok(())
}

async fn exercise_cli_and_callback_error_branches(
  dir: &std::path::Path,
  base: &str,
  gql: &str,
  discord_base: &str,
) -> Result<()> {
  let dir_paths = AppPaths {
    config_file: dir.to_path_buf(),
    config_dir: dir.to_path_buf(),
    cache_dir: dir.join("cache"),
  };
  let mut out = Vec::new();
  assert!(
    handle_config_command(
      ConfigAction::Init {
        api_base_url: base.to_owned(),
        discord_app_id: "123456789012345678".to_owned(),
        redirect_port: None,
      },
      &dir_paths,
      &mut out,
    )
    .is_err()
  );
  assert!(
    super::logout_with_store(&FailTokenStore, None, &mut out)
      .await
      .is_err()
  );
  let bad_login = Cli {
    config: Some(dir.to_path_buf()),
    api_base_url: None,
    discord_app_id: None,
    redirect_port: None,
    graphics: None,
    no_animation: false,
    token: None,
    guild: None,
    command: Some(Command::Login { headless: true }),
  };
  assert!(
    super::dispatch_cli_with_io(bad_login, &mut std::io::Cursor::new(b""), &mut out)
      .await
      .is_err()
  );
  let bad_ctx_cli = Cli {
    config: Some(dir.to_path_buf()),
    api_base_url: None,
    discord_app_id: None,
    redirect_port: None,
    graphics: None,
    no_animation: false,
    token: None,
    guild: None,
    command: None,
  };
  let Err(_) = super::build_session_context(&bad_ctx_cli, dir_paths) else {
    anyhow::bail!("expected directory config to fail");
  };
  exercise_login_io_errors(discord_base, &mut out).await?;
  let (msg_tx, mut msg_rx) = mpsc::unbounded_channel();
  let mut live = make_session(dir, base, gql, discord_base, GraphicsProtocol::HalfBlocks)?;
  live.msg_tx = msg_tx;
  live.pending_oauth = Some((
    PkcePair::generate()?,
    Url::parse("http://127.0.0.1:8123/callback")?,
  ));
  live.spawn_submit_callback("http://127.0.0.1:8123/callback?code=ok&state=wrong".to_owned());
  assert!(matches!(
    tokio::time::timeout(Duration::from_secs(2), msg_rx.recv()).await?,
    Some(AsyncMsg::Error { .. })
  ));
  live.spawn_load_guilds();
  assert!(matches!(
    tokio::time::timeout(Duration::from_secs(2), msg_rx.recv()).await?,
    Some(AsyncMsg::Guilds(_))
  ));
  Ok(())
}

async fn exercise_login_io_errors(discord_base: &str, out: &mut Vec<u8>) -> Result<()> {
  let busy = TcpListener::bind(("127.0.0.1", 0)).await?;
  let busy_port = busy.local_addr()?.port();
  let discord = DiscordOAuth::with_endpoints(
    "123456789012345678",
    Url::parse(&format!("{discord_base}/authorize"))?,
    Url::parse(&format!("{discord_base}/token"))?,
    Url::parse(&format!("{discord_base}/revoke"))?,
  )?;
  assert!(
    super::perform_cli_login(
      &discord,
      &FailTokenStore,
      Some(busy_port),
      true,
      &mut std::io::Cursor::new(b""),
      out,
    )
    .await
    .is_err()
  );
  let (cancel_tx, cancel_rx) = tokio::sync::watch::channel(false);
  drop(cancel_tx);
  let (msg_tx_unused, _msg_rx_unused) = mpsc::unbounded_channel();
  let Err(_) =
    super::run_login_flow(&discord, Some(busy_port), true, &msg_tx_unused, cancel_rx).await
  else {
    anyhow::bail!("expected busy port login flow to fail");
  };
  drop(busy);
  for mut w in [
    FailAfterWriter {
      fail_on: Some("Paste"),
      fail_flush: false,
    },
    FailAfterWriter {
      fail_on: None,
      fail_flush: true,
    },
  ] {
    assert!(
      super::perform_cli_login(
        &discord,
        &FailTokenStore,
        None,
        true,
        &mut FailReader,
        &mut w,
      )
      .await
      .is_err()
    );
  }
  assert!(
    super::perform_cli_login(&discord, &FailTokenStore, None, true, &mut FailReader, out)
      .await
      .is_err()
  );
  let shared = Arc::new(std::sync::Mutex::new(Vec::<u8>::new()));
  let (mut sw, mut sr) = (
    SharedWriter(Arc::clone(&shared)),
    SharedReader(Arc::clone(&shared)),
  );
  assert!(
    super::perform_cli_login(&discord, &FailTokenStore, None, true, &mut sr, &mut sw)
      .await
      .is_err()
  );
  let bad_discord = DiscordOAuth::with_endpoints(
    "123456789012345678",
    Url::parse(&format!("{discord_base}/authorize"))?,
    Url::parse(&format!("{discord_base}/missing-token"))?,
    Url::parse(&format!("{discord_base}/revoke"))?,
  )?;
  if let Ok(mut guard) = shared.lock() {
    guard.clear();
  }
  assert!(
    super::perform_cli_login(
      &bad_discord,
      &MemoryTokenStore::new(None),
      None,
      true,
      &mut sr,
      &mut sw,
    )
    .await
    .is_err()
  );
  Ok(())
}
