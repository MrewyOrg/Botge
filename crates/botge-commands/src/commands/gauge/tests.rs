//! Exercises `/gauge-emote` against loopback analysis sidecar, media, and Discord fixtures.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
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
use botge_app::Application;
use botge_test_support::{TestServer, example, http_for};
use serde_json::{Value, json};
use tokio::sync::mpsc;

use super::*;

/// `POST /v1/wilson` for the three-emote pool, `2 × 2`, `β = 6`, seed 2.
const ANSWER: &str = include_str!("mosaic.json");
const GUILD: NonZeroU64 = NonZeroU64::MIN;

type Recorded = Arc<Mutex<Vec<Value>>>;
type Answer = Arc<Mutex<(u16, Value)>>;

struct Fixture {
  _directory: tempfile::TempDir,
  commands: Commands,
  server: TestServer,
  answer: Answer,
  recorded: Recorded,
  discord: mpsc::UnboundedReceiver<(&'static str, Bytes)>,
}

fn interaction(subcommand: &str, options: &Value) -> Result<CommandInteraction> {
  Ok(serde_json::from_value(json!({
    "id": "9",
    "application_id": "42",
    "guild_id": GUILD.get().to_string(),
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
      "options": [{"name": subcommand, "type": 1, "options": options}]
    }
  }))?)
}

fn router(
  pixel: Vec<u8>,
  answer: Answer,
  recorded: Recorded,
  calls: mpsc::UnboundedSender<(&'static str, Bytes)>,
) -> Router {
  let (edits, deletes) = (calls.clone(), calls.clone());
  Router::new()
    .route(
      "/v1/wilson",
      post(move |Json(body): Json<Value>| {
        let (reply, log) = (Arc::clone(&answer), Arc::clone(&recorded));
        async move {
          if let Ok(mut log) = log.lock() {
            log.push(body);
          }
          let (status, body) = reply
            .lock()
            .map_or((500, Value::Null), |reply| reply.clone());
          (
            StatusCode::from_u16(status).unwrap_or(StatusCode::INTERNAL_SERVER_ERROR),
            Json(body),
          )
        }
      }),
    )
    .route("/7tv/emote/{id}/2x.png", get(move || async move { pixel }))
    .route(
      "/api/v10/interactions/9/fixture/callback",
      post(|| async { StatusCode::NO_CONTENT }),
    )
    .route(
      "/api/v10/webhooks/42/fixture/messages/@original",
      patch(move |body: Bytes| async move {
        drop(edits.send(("edit", body)));
        Json(serenity::all::Message::default())
      })
      .merge(delete(move || async move {
        drop(deletes.send(("delete", Bytes::new())));
        StatusCode::NO_CONTENT
      })),
    )
    .route(
      "/api/v10/webhooks/42/fixture",
      post(move |body: Bytes| async move {
        drop(calls.send(("followup", body)));
        Json(serenity::all::Message::default())
      }),
    )
}

impl Fixture {
  async fn new() -> Result<Self> {
    let answer = Arc::new(Mutex::new((200, serde_json::from_str(ANSWER)?)));
    let recorded = Arc::new(Mutex::new(Vec::new()));
    let (calls, discord) = mpsc::unbounded_channel();
    let server = TestServer::start(router(
      crate::tests::png_pixel()?,
      Arc::clone(&answer),
      Arc::clone(&recorded),
      calls,
    ))
    .await?;
    let directory = tempfile::tempdir()?;
    let store = Arc::new(crate::storage::Store::open(
      &directory.path().join("botge.redb"),
    )?);
    for emote in [
      example("Alpha", "1"),
      example("Beta", "2"),
      example("Gamma", "3"),
    ] {
      store.add_emote(botge_storage::CatalogEditor::system(GUILD), emote)?;
    }
    let mut overlay = example("OverlayHat", "4");
    overlay.overlaying = true;
    store.add_emote(botge_storage::CatalogEditor::system(GUILD), overlay)?;
    let mut application = Application::new(
      botge_domain::providers::Providers {
        seven_added: true,
        ..Default::default()
      },
      store,
    )?;
    application.use_provider_fixture(server.origin.clone());
    let client = AnalysisClient::new(&server.origin, None)?;
    let commands =
      Commands::new(Arc::new(application), Some(server.origin.clone())).with_analysis(client);
    Ok(Self {
      _directory: directory,
      commands,
      server,
      answer,
      recorded,
      discord,
    })
  }

  fn answer(&self, status: u16, body: Value) -> Result<()> {
    *self
      .answer
      .lock()
      .map_err(|_error| anyhow::anyhow!("poisoned"))? = (status, body);
    Ok(())
  }

  fn requests(&self) -> Vec<Value> {
    self
      .recorded
      .lock()
      .map_or_else(|_| Vec::new(), |log| log.clone())
  }

  /// Sends one interaction and returns the Discord calls it made.
  async fn run(&mut self, subcommand: &str, options: &Value) -> Result<Vec<(&str, String)>> {
    let http = http_for(&self.server);
    self
      .commands
      .respond(&http, interaction(subcommand, options)?)
      .await?;
    let mut calls = Vec::new();
    while let Ok((kind, body)) = self.discord.try_recv() {
      calls.push((kind, String::from_utf8_lossy(&body).into_owned()));
    }
    Ok(calls)
  }
}

fn followup(calls: &[(&str, String)]) -> String {
  calls
    .iter()
    .find(|(kind, _)| *kind == "followup")
    .map_or_else(String::new, |(_, body)| body.clone())
}

#[tokio::test]
async fn renders_a_verified_mosaic_grid() -> Result<()> {
  let mut fx = Fixture::new().await?;
  let calls = fx
    .run(
      MOSAIC,
      &json!([
        {"name": "width", "type": 4, "value": 2},
        {"name": "height", "type": 4, "value": 2}
      ]),
    )
    .await?;
  let (kind, edit) = calls.first().context("edit")?;
  assert_eq!(*kind, "edit");
  assert!(edit.contains("gauge-emote.png"), "{edit}");
  assert!(edit.contains("SU(3) plaquette mosaic"), "{edit}");
  assert_eq!(
    fx.requests(),
    [json!({"pool_size": 3, "width": 2, "height": 2, "beta_num": 6, "beta_den": 1})]
  );
  Ok(())
}

#[tokio::test]
async fn refuses_oversized_and_unverified_mosaics_privately() -> Result<()> {
  let mut fx = Fixture::new().await?;
  let calls = fx
    .run(
      MOSAIC,
      &json!([
        {"name": "width", "type": 4, "value": 6},
        {"name": "height", "type": 4, "value": 6}
      ]),
    )
    .await?;
  assert!(followup(&calls).contains("at most 30 plaquettes"));
  assert_eq!(fx.requests().len(), 0);

  let calls = fx
    .run(MOSAIC, &json!([{"name": "beta", "type": 3, "value": "5"}]))
    .await?;
  assert!(followup(&calls).contains("Choose `beta`"));

  let mut tampered: Value = serde_json::from_str(ANSWER)?;
  if let Some(mean) = tampered.get_mut("mean_trace") {
    *mean = json!(0.9);
  }
  fx.answer(200, tampered)?;
  let calls = fx
    .run(
      MOSAIC,
      &json!([
        {"name": "width", "type": 4, "value": 2},
        {"name": "height", "type": 4, "value": 2}
      ]),
    )
    .await?;
  assert_eq!(calls.first().map(|(kind, _)| *kind), Some("delete"));
  assert!(followup(&calls).contains("invalid response"));

  fx.answer(503, json!({"detail": "offline"}))?;
  let calls = fx.run(MOSAIC, &json!([])).await?;
  assert!(followup(&calls).contains("unavailable"));
  Ok(())
}

#[tokio::test]
async fn draws_a_flux_tube_without_the_sidecar() -> Result<()> {
  let mut fx = Fixture::new().await?;
  let calls = fx
    .run(
      CONFINE,
      &json!([
        {"name": "start", "type": 3, "value": "Alpha"},
        {"name": "end", "type": 3, "value": "Gamma"},
        {"name": "dimension", "type": 4, "value": 3},
        {"name": "beta", "type": 3, "value": "1/250"},
        {"name": "length", "type": 4, "value": 2}
      ]),
    )
    .await?;
  let (kind, edit) = calls.first().context("edit")?;
  assert_eq!(*kind, "edit");
  assert!(edit.contains("gauge-emote.png"), "{edit}");
  assert!(edit.contains("D = 3 · β = 1/250 · R = 2"), "{edit}");
  assert_eq!(fx.requests().len(), 0);

  let calls = fx
    .run(
      CONFINE,
      &json!([
        {"name": "start", "type": 3, "value": "Alpha"},
        {"name": "end", "type": 3, "value": "Gamma"},
        {"name": "dimension", "type": 4, "value": 3},
        {"name": "beta", "type": 3, "value": "1/400"}
      ]),
    )
    .await?;
  assert!(followup(&calls).contains("1/1000, 1/500, 1/250"));

  let calls = fx
    .run(
      CONFINE,
      &json!([
        {"name": "start", "type": 3, "value": "Missing"},
        {"name": "end", "type": 3, "value": "Gamma"}
      ]),
    )
    .await?;
  assert!(followup(&calls).contains("`Missing`"));

  let calls = fx
    .run(
      CONFINE,
      &json!([
        {"name": "start", "type": 3, "value": "OverlayHat"},
        {"name": "end", "type": 3, "value": "Gamma"}
      ]),
    )
    .await?;
  assert!(followup(&calls).contains("`OverlayHat` is an overlay emote"));
  Ok(())
}

#[test]
fn collapses_repeated_tiles_into_layers() {
  let (a, b) = (example("A", "1"), example("B", "2"));
  let (layers, cells) = distinct(&[&a, &b, &a, &a]);
  assert_eq!(layers.len(), 2);
  let indices: Vec<_> = cells.iter().flatten().map(|cell| cell.layer).collect();
  assert_eq!(indices, [0, 1, 0, 0]);
}
