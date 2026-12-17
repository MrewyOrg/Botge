//! Exercises `/robot-emote` against loopback sidecar, media, and Discord fixtures.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  clippy::unwrap_used,
  reason = "Fixture failures and assertion panics describe test failures"
)]

use std::sync::{Arc, Mutex};

use anyhow::Context as _;
use axum::{
  Json, Router,
  body::Bytes,
  http::StatusCode,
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
      "options": [{"name": "emotes", "type": 3, "value": emotes}]
    }
  }))?)
}

impl Fixture {
  async fn new(include_diagram: bool) -> Result<Self> {
    let pixel = crate::tests::png_pixel()?;
    let answer = Arc::new(Mutex::new((200, rollout_body(include_diagram))));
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
