//! Exercises `/robot-emote` against loopback sidecar, media, and Discord fixtures.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  clippy::unwrap_used,
  reason = "Fixture failures and assertion panics describe test failures"
)]

use std::sync::{
  Arc, Mutex,
  atomic::{AtomicBool, Ordering},
};

use anyhow::Context as _;
use axum::{
  Json, Router,
  body::Bytes,
  http::StatusCode,
  response::IntoResponse as _,
  routing::{delete, get, patch, post},
};
use base64::{Engine as _, engine::general_purpose::STANDARD};
use botge_app::Application;
use botge_robotics::plan_layout;
use botge_test_support::{TestServer, example};
use serde_json::{Value, json};
use tokio::sync::mpsc;

use super::*;

const WEBP: &[u8] = b"RIFF\0\0\0\0WEBP";

struct Fixture {
  _directory: tempfile::TempDir,
  commands: Commands,
  server: TestServer,
  discord: mpsc::UnboundedReceiver<(&'static str, Bytes)>,
  sidecar: Arc<Mutex<(u16, Value)>>,
  channel_ok: Arc<AtomicBool>,
}

fn rollout_body(include_diagram: bool) -> Value {
  let emote = example("Alpha", "1");
  let plan = RolloutPlan::new(
    vec![emote],
    RolloutConfig {
      size: Size::default(),
      mode: RenderMode::Animate,
      diagram: Diagram::Omit,
    },
  )
  .unwrap();
  let (_columns, slots) = plan_layout(&[false]).unwrap();
  let slot = slots.first().copied().unwrap();
  drop(plan);
  json!({
    "num_columns": 1,
    "slots": [{
      "index": slot.index,
      "column": slot.column,
      "layer": slot.layer,
      "overlay": slot.overlay,
      "bag_xyz": slot.bag_xyz,
      "stage_xyz": slot.stage_xyz,
      "final_xyz": slot.stage_xyz,
      "settle_error_m": 0.0,
      "settled": true
    }],
    "min_rim_clearance_m": 0.17,
    "min_jacobian_det": 0.02,
    "lyapunov_initial": 1.0,
    "lyapunov_final": 0.1,
    "sim_steps": 4,
    "frame_count": 2,
    "pick_order": [0],
    "media_mime": "image/webp",
    "media_b64": STANDARD.encode(WEBP),
    "diagram_png_b64": if include_diagram {
      json!("iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAQAAAC1HAwCAAAAC0lEQVR42mNkYAAAAAYAAjCB0C8AAAAASUVORK5CYII=")
    } else {
      Value::Null
    }
  })
}

fn interaction(emotes: &str) -> Result<CommandInteraction> {
  interaction_with(&json!([{"name": "emotes", "type": 3, "value": emotes}]))
}

fn interaction_with(options: &Value) -> Result<CommandInteraction> {
  interaction_sub(CLASSICAL, options)
}

fn interaction_sub(sub: &str, options: &Value) -> Result<CommandInteraction> {
  Ok(serde_json::from_value(json!({
    "id": "9",
    "application_id": "42",
    "guild_id": "1",
    "channel_id": "10",
    "token": "fixture",
    "version": 1,
    "locale": "en-US",
    "entitlements": [],
    "attachment_size_limit": 8 * 1024 * 1024,
    "user": crate::tests::user("7"),
    "data": {
      "id": "1",
      "name": NAME,
      "type": 1,
      "options": [{"name": sub, "type": 1, "options": options}]
    }
  }))?)
}

fn command_options(value: Value) -> Vec<CommandDataOption> {
  serde_json::from_value(value).unwrap()
}

impl Fixture {
  #[expect(
    clippy::too_many_lines,
    reason = "The loopback routes are one fixture and stay beside the assertions"
  )]
  async fn new(include_diagram: bool) -> Result<Self> {
    let pixel = crate::tests::png_pixel()?;
    let answer = Arc::new(Mutex::new((200, rollout_body(include_diagram))));
    let channel_ok = Arc::new(AtomicBool::new(false));
    let (calls, discord) = mpsc::unbounded_channel();
    let reply = Arc::clone(&answer);
    let edits = calls.clone();
    let deletes = calls.clone();
    let followups = calls.clone();
    let server = TestServer::start(
      Router::new()
        .route(
          "/v1/compose-rollout",
          post(move |Json(body): Json<Value>| {
            let reply = Arc::clone(&reply);
            async move {
              drop(body);
              let (status, payload) = reply
                .lock()
                .map_or((500, Value::Null), |reply| reply.clone());
              (
                StatusCode::from_u16(status).unwrap_or(StatusCode::INTERNAL_SERVER_ERROR),
                Json(payload),
              )
            }
          }),
        )
        .route("/7tv/emote/1/2x.png", get(move || async move { pixel }))
        .route(
          "/api/v10/interactions/9/fixture/callback",
          post(|| async { StatusCode::NO_CONTENT }),
        )
        .route(
          "/api/v10/webhooks/42/fixture/messages/@original",
          patch(move |body: Bytes| async move {
            drop(edits.send(("edit", body)));
            let mut message = serenity::all::Message::default();
            message.id = serenity::all::MessageId::new(77);
            message.channel_id = serenity::all::ChannelId::new(10);
            Json(message)
          })
          .merge(delete(move || async move {
            drop(deletes.send(("delete", Bytes::new())));
            StatusCode::NO_CONTENT
          })),
        )
        .route(
          "/api/v10/webhooks/42/fixture",
          post(move |body: Bytes| async move {
            drop(followups.send(("followup", body)));
            Json(serenity::all::Message::default())
          }),
        )
        .route(
          "/api/v10/channels/10/messages",
          post({
            let channel_ok = Arc::clone(&channel_ok);
            let calls = calls.clone();
            move |body: Bytes| {
              let channel_ok = Arc::clone(&channel_ok);
              let calls = calls.clone();
              async move {
                drop(calls.send(("channel", body)));
                if channel_ok.load(Ordering::Relaxed) {
                  let mut message = serenity::all::Message::default();
                  message.id = serenity::all::MessageId::new(78);
                  message.channel_id = serenity::all::ChannelId::new(10);
                  Json(message).into_response()
                } else {
                  StatusCode::INTERNAL_SERVER_ERROR.into_response()
                }
              }
            }
          }),
        ),
    )
    .await?;
    let directory = tempfile::tempdir()?;
    let store = Arc::new(crate::storage::Store::open(
      &directory.path().join("botge.redb"),
    )?);
    let guild = NonZeroU64::MIN;
    store.add_emote(
      botge_storage::CatalogEditor::system(guild),
      example("Alpha", "1"),
    )?;
    store.add_emote(
      botge_storage::CatalogEditor::system(guild),
      example("Beta", "2"),
    )?;
    let mut application = Application::new(
      botge_domain::providers::Providers {
        seven_added: true,
        ..Default::default()
      },
      store,
    )?;
    application.use_provider_fixture(server.origin.clone());
    let client = RoboticsClient::new(&server.origin, None)?;
    let commands =
      Commands::new(Arc::new(application), Some(server.origin.clone())).with_robotics(client);
    Ok(Self {
      _directory: directory,
      commands,
      server,
      discord,
      sidecar: answer,
      channel_ok,
    })
  }
}

#[tokio::test]
async fn builds_a_webp_reply_for_one_catalog_emote() -> Result<()> {
  let mut fixture = Fixture::new(false).await?;
  let http = crate::tests::http_for(&fixture.server);
  fixture
    .commands
    .respond(&http, interaction("Alpha")?)
    .await?;
  let (_kind, edit) = fixture.discord.recv().await.context("missing edit")?;
  let text = String::from_utf8_lossy(&edit);
  assert!(text.contains("robot-compose.webp"), "{text}");
  assert!(text.contains("1 col"), "{text}");
  assert!(fixture.commands.names().any(|name| name == NAME));
  Ok(())
}

#[tokio::test]
async fn rejects_an_unknown_emote_without_calling_the_sidecar() -> Result<()> {
  let mut fixture = Fixture::new(false).await?;
  let http = crate::tests::http_for(&fixture.server);
  fixture
    .commands
    .respond(&http, interaction("Missing")?)
    .await?;
  let (kind, _body) = fixture.discord.recv().await.context("missing delete")?;
  assert_eq!(kind, "delete");
  let (kind, followup) = fixture.discord.recv().await.context("missing followup")?;
  assert_eq!(kind, "followup");
  assert!(String::from_utf8_lossy(&followup).contains("unambiguous"));
  Ok(())
}

#[test]
fn parse_options_rejects_bad_lists_and_reads_mode_flags() -> Result<()> {
  let missing = parse_options(&[]).err().context("missing emotes")?;
  assert!(missing.contains("Enter between 1 and 4"), "{missing}");
  let blank = command_options(json!([{"name": "emotes", "type": 3, "value": "   "}]));
  let empty = parse_options(&blank).err().context("no names")?;
  assert!(empty.contains("Choose between 1 and 4"), "{empty}");
  let five = command_options(json!([{"name": "emotes", "type": 3, "value": "a b c d e"}]));
  assert!(parse_options(&five).is_err());
  let size = command_options(json!([
    {"name": "emotes", "type": 3, "value": "Alpha"},
    {"name": "size", "type": 4, "value": 9}
  ]));
  assert!(parse_options(&size).is_err());
  let flags = command_options(json!([
    {"name": "emotes", "type": 3, "value": "Alpha"},
    {"name": "animate", "type": 5, "value": false},
    {"name": "diagram", "type": 5, "value": true},
    {"name": "size", "type": 4, "value": 2}
  ]));
  let parsed = parse_options(&flags).unwrap();
  assert!(!parsed.config.mode.animate());
  assert!(parsed.config.diagram.is_included());
  assert_eq!(parsed.config.size.get(), 2);
  Ok(())
}

#[test]
fn settle_limits_uploads_and_classifies_timeouts() {
  let oversized = RoboticsReply::Rendered {
    bytes: vec![1; 8],
    filename: "robot-compose.webp",
    diagram_png: None,
    caption: String::new(),
  };
  assert!(matches!(
    settle(Ok(Ok(oversized)), 4),
    RoboticsReply::Failed(text) if text.contains("upload limit")
  ));
  let diagram = RoboticsReply::Rendered {
    bytes: vec![1],
    filename: "robot-compose.png",
    diagram_png: Some(vec![2; 8]),
    caption: String::new(),
  };
  assert!(matches!(
    settle(Ok(Ok(diagram)), 4),
    RoboticsReply::Failed(text) if text.contains("upload limit")
  ));
  let pending = std::future::pending::<()>();
  let elapsed = tokio::runtime::Builder::new_current_thread()
    .enable_time()
    .build()
    .unwrap()
    .block_on(async { tokio::time::timeout(std::time::Duration::from_millis(1), pending).await })
    .unwrap_err();
  assert!(matches!(
    settle(Err(elapsed), 100),
    RoboticsReply::Failed(text) if text == TIMED_OUT
  ));
  assert!(matches!(
    settle(Ok(Err(anyhow::anyhow!("boom"))), 100),
    RoboticsReply::Failed(text) if text == FAILED
  ));
  let elapsed = tokio::runtime::Builder::new_current_thread()
    .enable_time()
    .build()
    .unwrap()
    .block_on(async {
      tokio::time::timeout(
        std::time::Duration::from_millis(1),
        std::future::pending::<()>(),
      )
      .await
    })
    .unwrap_err();
  assert!(matches!(
    settle(Ok(Err(anyhow::Error::new(elapsed))), 100),
    RoboticsReply::Failed(text) if text == TIMED_OUT
  ));
}

#[test]
fn counted_plan_and_request_record_invalid_rollouts() {
  let metrics = botge_app::Metrics::default();
  let mut emote = example("Ghost", "9");
  emote.name.clear();
  assert!(matches!(
    counted_plan(vec![emote], RolloutConfig::default(), &metrics),
    Err(RoboticsReply::Failed(text)) if text.contains("invalid")
  ));
  let plan = counted_plan(
    vec![example("Alpha", "1")],
    RolloutConfig::default(),
    &metrics,
  )
  .unwrap();
  assert!(matches!(
    counted_request(&plan, &[], &metrics),
    Err(RoboticsReply::Failed(text)) if text.contains("invalid")
  ));
}

#[tokio::test]
async fn rejects_a_blank_emote_list_before_rendering() -> Result<()> {
  let mut fixture = Fixture::new(false).await?;
  let http = crate::tests::http_for(&fixture.server);
  fixture
    .commands
    .respond(
      &http,
      interaction_with(&json!([{"name": "emotes", "type": 3, "value": "   "}]))?,
    )
    .await?;
  let mut rejected = false;
  while let Ok(event) = fixture.discord.try_recv() {
    rejected |=
      event.0 == "followup" && String::from_utf8_lossy(&event.1).contains("Choose between 1 and 4");
  }
  assert!(rejected);
  Ok(())
}

#[test]
fn outcome_metric_labels_every_sidecar_failure() {
  assert_eq!(outcome_metric(RoboticsError::Busy), RoboticsOutcome::Busy);
  assert_eq!(
    outcome_metric(RoboticsError::Unavailable),
    RoboticsOutcome::Unavailable
  );
  assert_eq!(
    outcome_metric(RoboticsError::Refused),
    RoboticsOutcome::Refused
  );
  assert_eq!(
    outcome_metric(RoboticsError::Invalid),
    RoboticsOutcome::Invalid
  );
}

#[tokio::test]
async fn sends_a_png_strip_when_animation_is_off() -> Result<()> {
  let mut fixture = Fixture::new(false).await?;
  let png =
    "iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAQAAAC1HAwCAAAAC0lEQVR42mNkYAAAAAYAAjCB0C8AAAAASUVORK5CYII=";
  if let Ok(mut body) = fixture.sidecar.lock()
    && let Some(payload) = body.1.as_object_mut()
  {
    payload.insert("media_mime".into(), json!("image/png"));
    payload.insert("media_b64".into(), json!(png));
  }
  let http = crate::tests::http_for(&fixture.server);
  let options = json!([
    {"name": "emotes", "type": 3, "value": "Alpha"},
    {"name": "animate", "type": 5, "value": false}
  ]);
  fixture
    .commands
    .respond(&http, interaction_with(&options)?)
    .await?;
  let (_kind, edit) = fixture.discord.recv().await.context("missing edit")?;
  assert!(
    String::from_utf8_lossy(&edit).contains("robot-compose.png"),
    "{edit:?}"
  );
  Ok(())
}

#[tokio::test]
async fn posts_a_diagram_and_falls_back_to_a_followup() -> Result<()> {
  let mut posted = Fixture::new(true).await?;
  posted.channel_ok.store(true, Ordering::Relaxed);
  let http = crate::tests::http_for(&posted.server);
  let options = json!([
    {"name": "emotes", "type": 3, "value": "Alpha"},
    {"name": "diagram", "type": 5, "value": true}
  ]);
  posted
    .commands
    .respond(&http, interaction_with(&options)?)
    .await?;
  let mut saw_channel = false;
  while let Ok(event) = posted.discord.try_recv() {
    saw_channel |= event.0 == "channel";
  }
  assert!(saw_channel);

  let mut fallback = Fixture::new(true).await?;
  let http = crate::tests::http_for(&fallback.server);
  fallback
    .commands
    .respond(&http, interaction_with(&options)?)
    .await?;
  let mut saw_followup = false;
  while let Ok(event) = fallback.discord.try_recv() {
    if event.0 == "followup" {
      saw_followup = true;
      assert!(String::from_utf8_lossy(&event.1).contains("robotics-telemetry.png"));
    }
  }
  assert!(saw_followup);
  Ok(())
}

#[tokio::test]
async fn explains_a_busy_renderer_and_sidecar_failures() -> Result<()> {
  let mut fixture = Fixture::new(false).await?;
  let permit = fixture
    .commands
    .application
    .reserve_render_fixture()
    .await?;
  let http = crate::tests::http_for(&fixture.server);
  fixture
    .commands
    .respond(&http, interaction("Alpha")?)
    .await?;
  drop(permit);
  let mut busy = false;
  while let Ok(event) = fixture.discord.try_recv() {
    busy |= event.0 == "followup" && String::from_utf8_lossy(&event.1).contains("too many emotes");
  }
  assert!(busy);

  let mut missing = Fixture::new(false).await?;
  let http = crate::tests::http_for(&missing.server);
  missing
    .commands
    .respond(&http, interaction("Beta")?)
    .await?;
  let mut thumbnail_failed = false;
  while let Ok(event) = missing.discord.try_recv() {
    thumbnail_failed |=
      event.0 == "followup" && String::from_utf8_lossy(&event.1).contains("couldn't load");
  }
  assert!(thumbnail_failed);

  for (status, needle) in [(400_u16, "refused"), (503, "unavailable")] {
    let mut fixture = Fixture::new(false).await?;
    if let Ok(mut body) = fixture.sidecar.lock() {
      *body = (status, json!({}));
    }
    let http = crate::tests::http_for(&fixture.server);
    fixture
      .commands
      .respond(&http, interaction("Alpha")?)
      .await?;
    let mut matched = false;
    while let Ok(event) = fixture.discord.try_recv() {
      matched |= event.0 == "followup" && String::from_utf8_lossy(&event.1).contains(needle);
    }
    assert!(matched, "{status}");
  }
  let mut fixture = Fixture::new(false).await?;
  if let Ok(mut body) = fixture.sidecar.lock() {
    *body = (200, json!({}));
  }
  let http = crate::tests::http_for(&fixture.server);
  fixture
    .commands
    .respond(&http, interaction("Alpha")?)
    .await?;
  let mut invalid = false;
  while let Ok(event) = fixture.discord.try_recv() {
    invalid |= event.0 == "followup" && String::from_utf8_lossy(&event.1).contains("invalid");
  }
  assert!(invalid);
  Ok(())
}

#[test]
fn parse_quantum_options_validates_conflicts_and_bounds() {
  let conflict = command_options(json!([
    {"name": "emotes", "type": 3, "value": "Alpha"},
    {"name": "pairs", "type": 4, "value": 1}
  ]));
  assert!(parse_quantum_options(&conflict).is_err());

  let bad_pairs = command_options(json!([{"name": "pairs", "type": 4, "value": 3}]));
  assert!(parse_quantum_options(&bad_pairs).is_err());

  let bad_steps = command_options(json!([{"name": "steps", "type": 4, "value": 9}]));
  assert!(parse_quantum_options(&bad_steps).is_err());

  let default_quad = parse_quantum_options(&[]).unwrap();
  assert!(default_quad.queries.is_none());
  assert_eq!(default_quad.pairs, 2);
  assert_eq!(default_quad.steps.get(), 3);

  let bell = parse_quantum_options(&command_options(json!([
    {"name": "pairs", "type": 4, "value": 1},
    {"name": "steps", "type": 4, "value": 5}
  ])))
  .unwrap();
  assert_eq!(bell.pairs, 1);
  assert_eq!(bell.steps.get(), 5);
}

#[tokio::test]
async fn quantum_subcommand_fails_closed_without_quantum_client() -> Result<()> {
  let mut fixture = Fixture::new(false).await?;
  let http = crate::tests::http_for(&fixture.server);
  fixture
    .commands
    .respond(&http, interaction_sub(QUANTUM, &json!([]))?)
    .await?;
  let mut matched = false;
  while let Ok(event) = fixture.discord.try_recv() {
    matched |=
      event.0 == "followup" && String::from_utf8_lossy(&event.1).contains("isn't configured");
  }
  assert!(matched);
  Ok(())
}

#[tokio::test]
#[expect(
  clippy::indexing_slicing,
  clippy::too_many_lines,
  reason = "End-to-end loopback covers GHZ-4, Bell, custom emotes, QAOA, and 503 fail-closed"
)]
async fn quantum_subcommand_orchestrates_ghz4_bell_custom_and_fails_closed() -> Result<()> {
  use botge_quantum::QuantumClient;
  use botge_robotics::plan_layout_with_nudges;

  let pixel = crate::tests::png_pixel()?;
  let quad_status = Arc::new(Mutex::new(200_u16));
  let q_status = Arc::clone(&quad_status);
  let last_robotics = Arc::new(Mutex::new(Value::Null));
  let r_capture = Arc::clone(&last_robotics);
  let server = TestServer::start(
    Router::new()
      .route(
        "/v1/entangle-quad",
        post(move || {
          let q_status = Arc::clone(&q_status);
          async move {
            let status = *q_status.lock().unwrap();
            if status != 200 {
              return (
                StatusCode::from_u16(status).unwrap(),
                Json(json!({"detail": "quad rejection sampling budget exhausted"})),
              );
            }
            (
              StatusCode::OK,
              Json(json!({
                "mode": "entangle_quad",
                "qubits": 4,
                "base1_index": 0,
                "overlay1_index": 0,
                "base2_index": 1,
                "overlay2_index": 1
              })),
            )
          }
        }),
      )
      .route(
        "/v1/entangle",
        post(|| async {
          (
            StatusCode::OK,
            Json(json!({
              "mode": "entangle",
              "qubits": 2,
              "base_index": 0,
              "overlay_index": 1
            })),
          )
        }),
      )
      .route(
        "/v1/qaoa-schedule",
        post(|Json(req): Json<Value>| async move {
          let len = req["costs"].as_array().unwrap().len();
          let bits = len.next_power_of_two().trailing_zeros();
          (
            StatusCode::OK,
            Json(json!({
              "mode": "qaoa_schedule",
              "qubits": bits,
              "schedule_index": len - 1
            })),
          )
        }),
      )
      .route(
        "/v1/compose-rollout",
        post(move |Json(req): Json<Value>| {
          let r_capture = Arc::clone(&r_capture);
          async move {
            *r_capture.lock().unwrap() = req.clone();
            let items = req["items"].as_array().unwrap();
            let overlays: Vec<bool> = items
              .iter()
              .map(|i| i["overlay"].as_bool().unwrap())
              .collect();
            let nudges: Option<Vec<f64>> = req
              .get("column_nudges_m")
              .and_then(Value::as_array)
              .map(|arr| arr.iter().map(|v| v.as_f64().unwrap()).collect());
            let (num_columns, slots) =
              plan_layout_with_nudges(&overlays, nudges.as_deref()).unwrap();
            let pick_order: Vec<u8> = req.get("pick_order").and_then(Value::as_array).map_or_else(
              || slots.iter().map(|s| s.index).collect(),
              |arr| {
                arr
                  .iter()
                  .map(|v| u8::try_from(v.as_u64().unwrap()).unwrap())
                  .collect()
              },
            );
            let slot_json: Vec<Value> = slots
              .iter()
              .map(|slot| {
                json!({
                  "index": slot.index,
                  "column": slot.column,
                  "layer": slot.layer,
                  "overlay": slot.overlay,
                  "bag_xyz": slot.bag_xyz,
                  "stage_xyz": slot.stage_xyz,
                  "final_xyz": slot.stage_xyz,
                  "settle_error_m": 0.0,
                  "settled": true
                })
              })
              .collect();
            Json(json!({
              "num_columns": num_columns,
              "slots": slot_json,
              "min_rim_clearance_m": 0.17,
              "min_jacobian_det": 0.02,
              "lyapunov_initial": 1.0,
              "lyapunov_final": 0.1,
              "sim_steps": 4,
              "frame_count": 2,
              "pick_order": pick_order,
              "media_mime": "image/webp",
              "media_b64": STANDARD.encode(WEBP),
              "diagram_png_b64": null
            }))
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
        "/api/v10/interactions/9/fixture/callback",
        post(|| async { StatusCode::NO_CONTENT }),
      )
      .route(
        "/api/v10/webhooks/42/fixture/messages/@original",
        patch(|| async {
          let mut message = serenity::all::Message::default();
          message.id = serenity::all::MessageId::new(77);
          message.channel_id = serenity::all::ChannelId::new(10);
          Json(message)
        })
        .merge(delete(|| async { StatusCode::NO_CONTENT })),
      )
      .route(
        "/api/v10/webhooks/42/fixture",
        post(|| async { Json(serenity::all::Message::default()) }),
      ),
  )
  .await?;
  let directory = tempfile::tempdir()?;
  let store = Arc::new(crate::storage::Store::open(
    &directory.path().join("botge.redb"),
  )?);
  let guild = NonZeroU64::MIN;
  let mut over1 = example("Hat", "3");
  over1.overlaying = true;
  let mut over2 = example("Star", "4");
  over2.overlaying = true;
  for emote in [example("Alpha", "1"), example("Beta", "2"), over1, over2] {
    store.add_emote(botge_storage::CatalogEditor::system(guild), emote)?;
  }
  let mut application = Application::new(
    botge_domain::providers::Providers {
      seven_added: true,
      ..Default::default()
    },
    store,
  )?;
  application.use_provider_fixture(server.origin.clone());
  let commands = Commands::new(Arc::new(application), Some(server.origin.clone()))
    .with_robotics(RoboticsClient::new(&server.origin, None)?)
    .with_quantum(QuantumClient::new(&server.origin, None)?);
  let http = crate::tests::http_for(&server);

  // Default quantum call draws GHZ-4 (2 pairs) + QAOA pick order.
  commands
    .respond(&http, interaction_sub(QUANTUM, &json!([]))?)
    .await?;
  let sent_ghz = last_robotics.lock().unwrap().clone();
  assert_eq!(sent_ghz["items"].as_array().unwrap().len(), 4);
  assert_eq!(sent_ghz["quantum_telemetry"]["circuit"], "GHZ-4");
  assert!(sent_ghz["pick_order"].is_array());

  // pairs=1 draws Bell pair (1 legal order, no QAOA needed).
  commands
    .respond(
      &http,
      interaction_sub(QUANTUM, &json!([{"name": "pairs", "type": 4, "value": 1}]))?,
    )
    .await?;
  let sent_bell = last_robotics.lock().unwrap().clone();
  assert_eq!(sent_bell["items"].as_array().unwrap().len(), 2);
  assert_eq!(sent_bell["quantum_telemetry"]["circuit"], "Bell");

  // Custom emotes use Bell-Fejér displacement without classical RNG.
  commands
    .respond(
      &http,
      interaction_sub(
        QUANTUM,
        &json!([{"name": "emotes", "type": 3, "value": "Alpha Beta"}]),
      )?,
    )
    .await?;
  let sent_custom = last_robotics.lock().unwrap().clone();
  assert_eq!(sent_custom["quantum_telemetry"]["circuit"], "Bell-Fejér");

  // Quantum 503 fails closed without touching robotics sidecar.
  *quad_status.lock().unwrap() = 503;
  *last_robotics.lock().unwrap() = Value::Null;
  commands
    .respond(&http, interaction_sub(QUANTUM, &json!([]))?)
    .await?;
  assert!(last_robotics.lock().unwrap().is_null());

  // Unknown subcommand fails closed with usage hint.
  commands
    .respond(&http, interaction_sub("unknown", &json!([]))?)
    .await?;
  assert!(last_robotics.lock().unwrap().is_null());

  // Invalid custom emote name and bad quantum emote count fail closed.
  commands
    .respond(
      &http,
      interaction_sub(
        QUANTUM,
        &json!([{"name": "emotes", "type": 3, "value": "Missing"}]),
      )?,
    )
    .await?;
  assert!(last_robotics.lock().unwrap().is_null());
  let five = command_options(json!([{"name": "emotes", "type": 3, "value": "a b c d e"}]));
  assert!(matches!(parse_quantum_options(&five), Err(_msg)));

  // Invalid quantum options (conflict) fail closed through evaluate_quantum.
  commands
    .respond(
      &http,
      interaction_sub(
        QUANTUM,
        &json!([
          {"name": "emotes", "type": 3, "value": "Alpha"},
          {"name": "pairs", "type": 4, "value": 1}
        ]),
      )?,
    )
    .await?;
  assert!(last_robotics.lock().unwrap().is_null());

  // Closed quantum client triggers Bell-Fejér, quad, empty-layout, and QAOA fail-closed paths.
  let dead_listener = tokio::net::TcpListener::bind("127.0.0.1:0").await?;
  let dead_url = crate::commands::Url::parse(&format!("http://{}", dead_listener.local_addr()?))?;
  drop(dead_listener);
  let dead_quantum = QuantumClient::new(&dead_url, None)?;
  let empty_dir = tempfile::tempdir()?;
  let empty_store = Arc::new(crate::storage::Store::open(
    &empty_dir.path().join("botge.redb"),
  )?);
  let empty_app = Application::new(botge_domain::providers::Providers::default(), empty_store)?;
  let empty_catalog = empty_app.catalog(Some(guild)).await?;
  let metrics = empty_app.metrics();
  let bell_opts = parse_quantum_options(&command_options(json!([
    {"name": "pairs", "type": 4, "value": 1}
  ])))
  .unwrap();
  assert!(matches!(
    draw_quantum_emotes(&empty_catalog, &dead_quantum, &bell_opts, metrics).await,
    Err(RoboticsReply::Failed(_))
  ));
  let quad_opts = parse_quantum_options(&[]).unwrap();
  assert!(matches!(
    draw_quantum_emotes(&empty_catalog, &dead_quantum, &quad_opts, metrics).await,
    Err(RoboticsReply::Failed(_))
  ));
  let full_catalog = commands.application.catalog(Some(guild)).await?;
  assert!(matches!(
    draw_quantum_emotes(&full_catalog, &dead_quantum, &bell_opts, metrics).await,
    Err(RoboticsReply::Failed(_))
  ));
  let custom_opts = parse_quantum_options(&command_options(json!([
    {"name": "emotes", "type": 3, "value": "Alpha"}
  ])))
  .unwrap();
  assert!(matches!(
    draw_quantum_emotes(&full_catalog, &dead_quantum, &custom_opts, metrics).await,
    Err(RoboticsReply::Failed(_))
  ));
  let empty_draw = QuantumDraw {
    emotes: Vec::new(),
    circuit: "Bell",
    steps: Steps::default(),
    disp_pair1: 0.0,
    disp_pair2: 0.0,
    disp_bases: 0.0,
  };
  assert!(matches!(
    build_quantum_params(&dead_quantum, &empty_draw, metrics).await,
    Err(RoboticsReply::Failed(_))
  ));
  let qaoa_draw = QuantumDraw {
    emotes: vec![example("Alpha", "1"), example("Beta", "2")],
    circuit: "Bell-Fejér",
    steps: Steps::default(),
    disp_pair1: 0.1,
    disp_pair2: -0.1,
    disp_bases: 0.1,
  };
  assert!(matches!(
    build_quantum_params(&dead_quantum, &qaoa_draw, metrics).await,
    Err(RoboticsReply::Failed(_))
  ));

  // evaluate_quantum propagates build_quantum_params errors cleanly.
  let qaoa_only_server = TestServer::start(
    Router::new()
      .route(
        "/v1/entangle-quad",
        post(|| async {
          (
            StatusCode::OK,
            Json(json!({
              "mode": "entangle_quad",
              "qubits": 4,
              "base1_index": 0,
              "overlay1_index": 0,
              "base2_index": 1,
              "overlay2_index": 1
            })),
          )
        }),
      )
      .route(
        "/v1/qaoa-schedule",
        post(|| async {
          (
            StatusCode::SERVICE_UNAVAILABLE,
            Json(json!({"detail": "qaoa rejection sampling budget exhausted"})),
          )
        }),
      ),
  )
  .await?;
  let qaoa_fail_commands = Commands::new(
    Arc::clone(&commands.application),
    Some(server.origin.clone()),
  )
  .with_robotics(RoboticsClient::new(&server.origin, None)?)
  .with_quantum(QuantumClient::new(&qaoa_only_server.origin, None)?);
  assert!(matches!(
    qaoa_fail_commands
      .evaluate_quantum(
        &RoboticsClient::new(&server.origin, None)?,
        &QuantumClient::new(&qaoa_only_server.origin, None)?,
        &[],
        Some(guild),
      )
      .await?,
    RoboticsReply::Failed(_)
  ));
  Ok(())
}

#[test]
fn quantum_outcome_labels_every_sidecar_failure() {
  assert_eq!(quantum_outcome(QuantumError::Busy), QuantumOutcome::Busy);
  assert_eq!(
    quantum_outcome(QuantumError::Unavailable),
    QuantumOutcome::Unavailable
  );
  assert_eq!(
    quantum_outcome(QuantumError::Refused),
    QuantumOutcome::Refused
  );
  assert_eq!(
    quantum_outcome(QuantumError::Exhausted),
    QuantumOutcome::Exhausted
  );
  assert_eq!(
    quantum_outcome(QuantumError::Invalid),
    QuantumOutcome::Invalid
  );
  assert!(matches!(failed_reply("x"), RoboticsReply::Failed(msg) if msg == FAILED));
  assert!(matches!(invalid_reply(), RoboticsReply::Failed(msg) if msg.contains("invalid")));
}
