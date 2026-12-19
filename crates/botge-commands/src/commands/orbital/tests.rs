//! Exercises `/orbit-emote` against loopback sidecar, media, and Discord fixtures.

#![expect(
  clippy::expect_used,
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  clippy::unwrap_used,
  reason = "Fixture failures and assertion panics describe test failures"
)]

use std::{
  sync::{
    Arc, Mutex,
    atomic::{AtomicBool, Ordering},
  },
  time::Duration,
};

use axum::{
  Json, Router,
  body::Bytes,
  http::StatusCode,
  response::IntoResponse as _,
  routing::{delete, get, patch, post},
};
use base64::{Engine as _, engine::general_purpose::STANDARD};
use botge_app::Application;
use botge_orbital::certified_spec;
use botge_test_support::{TestServer, example};
use serde_json::{Value, json};
use tokio::sync::mpsc;

use super::*;

const WEBP: &[u8] = b"RIFF\x10\x00\x00\x00WEBPVP8 ";
const PNG: &[u8] = b"\x89PNG\r\n\x1a\n\x00\x00\x00\rIHDR";

fn str_opt(name: &str, value: &str) -> CommandDataOption {
  serde_json::from_value(json!({ "type": 3, "name": name, "value": value })).unwrap()
}

fn int_opt(name: &str, value: i64) -> CommandDataOption {
  serde_json::from_value(json!({ "type": 4, "name": name, "value": value })).unwrap()
}

fn bool_opt(name: &str, value: bool) -> CommandDataOption {
  serde_json::from_value(json!({ "type": 5, "name": name, "value": value })).unwrap()
}

fn rollout_body(scenario: Scenario, animate: bool, include_diagram: bool) -> Value {
  let spec = certified_spec(scenario).unwrap();
  let (mime, bytes) = if animate {
    ("image/webp", WEBP)
  } else {
    ("image/png", PNG)
  };
  json!({
    "scenario": scenario.as_str(),
    "initial_energy": spec.exact_energy.unwrap_or(-2.0),
    "initial_ang_mom": spec.ang_mom,
    "max_energy_drift": 1e-6,
    "max_ang_mom_drift": 1e-12,
    "min_inertia": spec.sundman_floor + 0.2,
    "sundman_floor": spec.sundman_floor,
    "min_separation": 0.02,
    "final_ftle": 0.9,
    "sim_steps": 1000,
    "frame_count": 72,
    "media_mime": mime,
    "media_b64": STANDARD.encode(bytes),
    "diagram_png_b64": include_diagram.then(|| STANDARD.encode(PNG)),
  })
}

struct Fixture {
  _directory: tempfile::TempDir,
  commands: Commands,
  server: TestServer,
  discord: mpsc::UnboundedReceiver<(&'static str, Bytes)>,
  sidecar: Arc<Mutex<(u16, Value)>>,
  channel_ok: Arc<AtomicBool>,
}

fn discord_router(
  sidecar: Arc<Mutex<(u16, Value)>>,
  channel_ok: Arc<AtomicBool>,
  pixel: Bytes,
  tx: mpsc::UnboundedSender<(&'static str, Bytes)>,
) -> Router {
  let edits = tx.clone();
  let deletes = tx.clone();
  let followups = tx.clone();
  let channels = tx;
  Router::new()
    .route(
      "/v1/rollout",
      post(move || {
        let state = Arc::clone(&sidecar);
        async move {
          let (status, body) = state.lock().unwrap().clone();
          (StatusCode::from_u16(status).unwrap(), Json(body)).into_response()
        }
      }),
    )
    .route(
      "/7tv/emote/1/2x.png",
      get({
        let p = pixel.clone();
        move || async move { p }
      }),
    )
    .route(
      "/7tv/emote/2/2x.png",
      get({
        let p = pixel.clone();
        move || async move { p }
      }),
    )
    .route(
      "/7tv/emote/3/2x.png",
      get({
        let p = pixel.clone();
        move || async move { p }
      }),
    )
    .route("/7tv/emote/4/2x.png", get(move || async move { pixel }))
    .route(
      "/api/v10/interactions/1/fixture/callback",
      post(|| async { StatusCode::NO_CONTENT }),
    )
    .route(
      "/api/v10/webhooks/42/fixture/messages/@original",
      patch(move |body: Bytes| {
        let edits = edits.clone();
        async move {
          drop(edits.send(("edit", body)));
          let mut message = serenity::all::Message::default();
          message.id = serenity::all::MessageId::new(77);
          message.channel_id = serenity::all::ChannelId::new(10);
          Json(message)
        }
      })
      .merge(delete(move || {
        let deletes = deletes.clone();
        async move {
          drop(deletes.send(("delete", Bytes::new())));
          StatusCode::NO_CONTENT
        }
      })),
    )
    .route(
      "/api/v10/webhooks/42/fixture",
      post(move |body: Bytes| {
        let followups = followups.clone();
        async move {
          drop(followups.send(("followup", body)));
          Json(serenity::all::Message::default())
        }
      }),
    )
    .route(
      "/api/v10/channels/10/messages",
      post(move |body: Bytes| {
        let channels = channels.clone();
        let ch_ok = Arc::clone(&channel_ok);
        async move {
          drop(channels.send(("channel", body)));
          if ch_ok.load(Ordering::Relaxed) {
            let mut message = serenity::all::Message::default();
            message.id = serenity::all::MessageId::new(78);
            message.channel_id = serenity::all::ChannelId::new(10);
            (StatusCode::OK, Json(message)).into_response()
          } else {
            (StatusCode::FORBIDDEN, "no perms").into_response()
          }
        }
      }),
    )
}

impl Fixture {
  async fn new() -> Result<Self> {
    let pixel = Bytes::from(crate::tests::png_pixel()?);
    let sidecar = Arc::new(Mutex::new((
      200u16,
      rollout_body(Scenario::Classic, true, true),
    )));
    let channel_ok = Arc::new(AtomicBool::new(true));
    let (tx, discord) = mpsc::unbounded_channel();
    let app = discord_router(Arc::clone(&sidecar), Arc::clone(&channel_ok), pixel, tx);
    let server = TestServer::start(app).await?;
    let directory = tempfile::tempdir()?;
    let store = Arc::new(crate::storage::Store::open(
      &directory.path().join("botge.redb"),
    )?);
    let guild = NonZeroU64::new(9).unwrap();
    for (name, id) in [
      ("Alpha", "1"),
      ("Beta", "2"),
      ("Gamma", "3"),
      ("Delta", "4"),
    ] {
      store.add_emote(
        botge_storage::CatalogEditor::system(guild),
        example(name, id),
      )?;
    }
    let mut application = Application::new(
      botge_domain::providers::Providers {
        seven_added: true,
        ..Default::default()
      },
      store,
    )?;
    application.use_provider_fixture(server.origin.clone());
    let client = OrbitalClient::new(&server.origin, None)?;
    let commands =
      Commands::new(Arc::new(application), Some(server.origin.clone())).with_orbital(client);
    Ok(Self {
      _directory: directory,
      commands,
      server,
      discord,
      sidecar,
      channel_ok,
    })
  }

  fn interaction(options: Vec<CommandDataOption>) -> CommandInteraction {
    let mut cmd: CommandInteraction = serde_json::from_value(json!({
      "id": "1",
      "application_id": "42",
      "type": 2,
      "token": "fixture",
      "version": 1,
      "guild_id": "9",
      "channel_id": "10",
      "attachment_size_limit": 25_000_000,
      "locale": "en-US",
      "entitlements": [],
      "data": { "id": "2", "name": NAME, "type": 1, "options": [] },
      "user": crate::tests::user("7")
    }))
    .unwrap();
    cmd.data.options = options;
    cmd
  }
}

#[test]
fn parse_options_validates_tokens_scenario_and_size() {
  let parsed = parse_options(&[str_opt("emotes", "a b c")]).expect("valid defaults");
  assert_eq!(parsed.queries, vec!["a", "b", "c"]);
  assert_eq!(parsed.config.scenario, Scenario::Classic);
  assert_eq!(parsed.config.size.get(), 2);
  assert!(parsed.config.mode.animate());
  assert!(!parsed.config.diagram.is_included());

  let parsed = parse_options(&[
    str_opt("emotes", "a hat b c"),
    str_opt("scenario", "pythagorean"),
    int_opt("size", 4),
    bool_opt("animate", false),
    bool_opt("diagram", true),
  ])
  .expect("valid custom");
  assert_eq!(parsed.config.scenario, Scenario::Pythagorean);
  assert_eq!(parsed.config.size.get(), 4);
  assert!(!parsed.config.mode.animate());
  assert!(parsed.config.diagram.is_included());

  assert!(parse_options(&[]).is_err());
  assert!(parse_options(&[str_opt("emotes", "a b")]).is_err());
  assert!(parse_options(&[str_opt("emotes", "a b c d e f g")]).is_err());
  assert!(parse_options(&[str_opt("emotes", "a b c"), str_opt("scenario", "bad")]).is_err());
  assert!(parse_options(&[str_opt("emotes", "a b c"), int_opt("size", 9)]).is_err());
}

#[tokio::test]
async fn settle_and_metrics_map_every_outcome() {
  assert!(matches!(
    settle(
      Ok(Ok(OrbitalReply::Rendered {
        bytes: vec![0; 32],
        filename: "orbit-emote.webp",
        diagram_png: None,
        caption: "ok".into(),
      })),
      16
    ),
    OrbitalReply::Failed(_)
  ));
  assert!(matches!(
    settle(Ok(Err(anyhow::anyhow!("boom"))), 1024),
    OrbitalReply::Failed(_)
  ));
  assert!(matches!(
    settle(
      Ok(Ok(OrbitalReply::Rendered {
        bytes: vec![0; 8],
        filename: "orbit-emote.webp",
        diagram_png: Some(vec![0; 32]),
        caption: "ok".into(),
      })),
      16
    ),
    OrbitalReply::Failed(_)
  ));
  let elapsed = tokio::time::timeout(Duration::from_nanos(1), async {
    tokio::time::sleep(Duration::from_millis(20)).await;
  })
  .await
  .unwrap_err();
  assert!(matches!(
    settle(Err(elapsed), 1024),
    OrbitalReply::Failed(_)
  ));
  let elapsed2 = tokio::time::timeout(Duration::from_nanos(1), async {
    tokio::time::sleep(Duration::from_millis(20)).await;
  })
  .await
  .unwrap_err();
  assert!(matches!(
    settle(Ok(Err(anyhow::Error::new(elapsed2))), 1024),
    OrbitalReply::Failed(_)
  ));
  let metrics = botge_app::Metrics::default();
  let plan = RolloutPlan::new(
    vec![
      example("Alpha", "1"),
      example("Beta", "2"),
      example("Gamma", "3"),
    ],
    RolloutConfig::default(),
  )
  .unwrap();
  assert!(matches!(
    counted_request(&plan, &[], &metrics),
    Err(OrbitalReply::Failed(_))
  ));
  assert_eq!(outcome_metric(OrbitalError::Busy), OrbitalOutcome::Busy);
  assert_eq!(
    outcome_metric(OrbitalError::Unavailable),
    OrbitalOutcome::Unavailable
  );
  assert_eq!(
    outcome_metric(OrbitalError::Refused),
    OrbitalOutcome::Refused
  );
  assert_eq!(
    outcome_metric(OrbitalError::Invalid),
    OrbitalOutcome::Invalid
  );
}

#[tokio::test]
async fn respond_orbital_covers_success_fallback_and_errors() -> Result<()> {
  let mut fx = Fixture::new().await?;
  let http = crate::tests::http_for(&fx.server);

  // Animated + diagram (channel reply succeeds) via Commands::respond dispatch
  let cmd = Fixture::interaction(vec![
    str_opt("emotes", "Alpha Beta Gamma"),
    bool_opt("diagram", true),
  ]);
  fx.commands.respond(&http, cmd.clone()).await?;
  assert_eq!(fx.discord.try_recv()?.0, "edit");
  assert_eq!(fx.discord.try_recv()?.0, "channel");

  // Animated + diagram (channel reply 403 -> followup fallback)
  fx.channel_ok.store(false, Ordering::Relaxed);
  fx.commands.respond(&http, cmd).await?;
  assert_eq!(fx.discord.try_recv()?.0, "edit");
  assert_eq!(fx.discord.try_recv()?.0, "channel");
  assert_eq!(fx.discord.try_recv()?.0, "followup");

  // Still PNG strip, no diagram
  *fx.sidecar.lock().unwrap() = (200, rollout_body(Scenario::Pythagorean, false, false));
  let strip = Fixture::interaction(vec![
    str_opt("emotes", "Alpha Beta Gamma"),
    str_opt("scenario", "pythagorean"),
    bool_opt("animate", false),
  ]);
  fx.commands.respond(&http, strip.clone()).await?;
  assert_eq!(fx.discord.try_recv()?.0, "edit");

  // 4 base emotes -> counted_plan fails -> delete + ephemeral followup
  let four_base = Fixture::interaction(vec![str_opt("emotes", "Alpha Beta Gamma Delta")]);
  fx.commands.respond(&http, four_base).await?;
  assert_eq!(fx.discord.try_recv()?.0, "delete");
  assert_eq!(fx.discord.try_recv()?.0, "followup");

  // Unknown emote -> delete + ephemeral followup
  let missing = Fixture::interaction(vec![str_opt("emotes", "Alpha Beta Nobody")]);
  fx.commands.respond(&http, missing).await?;
  assert_eq!(fx.discord.try_recv()?.0, "delete");
  assert_eq!(fx.discord.try_recv()?.0, "followup");

  // Invalid options -> delete + ephemeral followup
  let invalid = Fixture::interaction(vec![str_opt("emotes", "Alpha")]);
  fx.commands.respond(&http, invalid).await?;
  assert_eq!(fx.discord.try_recv()?.0, "delete");
  assert_eq!(fx.discord.try_recv()?.0, "followup");

  // Sidecar 502 -> delete + ephemeral followup
  *fx.sidecar.lock().unwrap() = (502, json!({}));
  fx.commands.respond(&http, strip.clone()).await?;
  assert_eq!(fx.discord.try_recv()?.0, "delete");
  assert_eq!(fx.discord.try_recv()?.0, "followup");

  // Render busy -> delete + ephemeral followup
  let permit = fx.commands.application.reserve_render_fixture().await?;
  fx.commands.respond(&http, strip).await?;
  drop(permit);
  assert_eq!(fx.discord.try_recv()?.0, "delete");
  assert_eq!(fx.discord.try_recv()?.0, "followup");

  // Names list includes orbit-emote, and unrelated command skips respond_orbital
  assert!(fx.commands.names().any(|name| name == NAME));
  let mut other = Fixture::interaction(vec![]);
  other.data.name = "emote-shortcuts".into();
  fx.commands.respond(&http, other).await?;

  Ok(())
}
