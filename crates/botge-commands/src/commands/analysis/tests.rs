//! Exercises `/path-emote` against loopback analysis sidecar, media, and Discord fixtures.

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

const SAMPLE_PNG_B64: &str =
  "iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAQAAAC1HAwCAAAAC0lEQVR42mNkYAAAAAYAAjCB0C8AAAAASUVORK5CYII=";

struct Fixture {
  _directory: tempfile::TempDir,
  store: Arc<crate::storage::Store>,
  commands: Commands,
  server: TestServer,
  answer: Arc<Mutex<(u16, Value)>>,
  reply_status: Arc<Mutex<u16>>,
  recorded: Arc<Mutex<Vec<Value>>>,
  discord: mpsc::UnboundedReceiver<(&'static str, Bytes)>,
}

const GUILD: NonZeroU64 = NonZeroU64::MIN;

/// Sidecar answer for `N = 2`, `T = 2`, `ω = 1` with sampled slices `(-0.5, 0.5)`, computed by the
/// Python sidecar's closed forms so `Plan::resolve` accepts it.
fn default_answer(start_idx: u16, end_idx: u16, with_diagram: bool) -> Value {
  json!({
    "trajectory": [start_idx, 1, 1, end_idx],
    "start_coord": -2.0,
    "end_coord": 2.0,
    "interior_coords": [-0.5, 0.5],
    "classical_coords": [-0.580_645_161_290_322_6, 0.580_645_161_290_322_6],
    "step_size": 0.666_666_666_666_666_6,
    "dispersion_kappa": 0.982_350_450_711_775_3,
    "prefactor_ratio": 1.045_685_380_276_781_8,
    "classical_action": 5.591_397_849_462_366,
    "sample_action": 5.625,
    "discrete_observable": 0.664_692_227_647_482_7,
    "continuum_observable": 0.380_797_077_977_882_37,
    "diagram_png_b64": if with_diagram { json!(SAMPLE_PNG_B64) } else { Value::Null }
  })
}

/// The same slices for `N = 2`, `T = 3`, `ω = 2`.
fn stiff_answer(start_idx: u16, end_idx: u16) -> Value {
  json!({
    "trajectory": [start_idx, 1, 1, end_idx],
    "start_coord": -2.0,
    "end_coord": 2.0,
    "interior_coords": [-0.5, 0.5],
    "classical_coords": [-0.285_714_285_714_285_8, 0.285_714_285_714_285_64],
    "step_size": 1.0,
    "dispersion_kappa": 1.762_747_174_039_086,
    "prefactor_ratio": 1.697_532_483_889_817,
    "classical_action": 11.428_571_428_571_43,
    "sample_action": 11.75,
    "discrete_observable": 0.253_061_224_489_795_96,
    "continuum_observable": 0.248_763_688_421_682_64,
    "diagram_png_b64": SAMPLE_PNG_B64
  })
}

fn interaction(options: &Value, limit: usize) -> Result<CommandInteraction> {
  Ok(serde_json::from_value(json!({
    "id": "9",
    "application_id": "42",
    "guild_id": GUILD.get().to_string(),
    "channel_id": "10",
    "token": "fixture",
    "version": 1,
    "locale": "en-US",
    "entitlements": [],
    "attachment_size_limit": limit,
    "user": crate::tests::user("7"),
    "data": {
      "id": "1",
      "name": NAME,
      "type": 1,
      "options": options
    }
  }))?)
}

fn fixture_router(
  pixel: Vec<u8>,
  answer: Arc<Mutex<(u16, Value)>>,
  recorded: Arc<Mutex<Vec<Value>>>,
  reply_status: Arc<Mutex<u16>>,
  calls: mpsc::UnboundedSender<(&'static str, Bytes)>,
) -> Router {
  let (edits, deletes, replies) = (calls.clone(), calls.clone(), calls.clone());
  Router::new()
    .route(
      "/v1/path-integral",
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
      "/api/v10/channels/10/messages",
      post(move |body: Bytes| {
        let (replies, reply_code) = (replies.clone(), Arc::clone(&reply_status));
        async move {
          let status = reply_code.lock().map_or(500, |code| *code);
          if status == 200 {
            drop(replies.send(("reply", body)));
            (
              StatusCode::OK,
              Json(serde_json::to_value(serenity::all::Message::default()).unwrap_or(Value::Null)),
            )
          } else {
            (
              StatusCode::from_u16(status).unwrap_or(StatusCode::FORBIDDEN),
              Json(json!({"code": 50013, "message": "Missing Permissions"})),
            )
          }
        }
      }),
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
  async fn new() -> Result<(Self, u16, u16)> {
    let pixel = crate::tests::png_pixel()?;
    let emotes = [
      example("Alpha", "1"),
      example("Beta", "2"),
      example("Gamma", "3"),
    ];
    let pool = Pool::new(&emotes, &emotes[0], &emotes[2])?;
    let (start_idx, end_idx) = (pool.start_index(), pool.end_index());

    let answer = Arc::new(Mutex::new((200, default_answer(start_idx, end_idx, false))));
    let reply_status = Arc::new(Mutex::new(200));
    let recorded = Arc::new(Mutex::new(Vec::new()));
    let (calls, discord) = mpsc::unbounded_channel();
    let server = TestServer::start(fixture_router(
      pixel,
      Arc::clone(&answer),
      Arc::clone(&recorded),
      Arc::clone(&reply_status),
      calls,
    ))
    .await?;
    let directory = tempfile::tempdir()?;
    let store = Arc::new(crate::storage::Store::open(
      &directory.path().join("botge.redb"),
    )?);
    for emote in &emotes {
      store.add_emote(botge_storage::CatalogEditor::system(GUILD), emote.clone())?;
    }
    let mut overlay = example("OverlayHat", "4");
    overlay.overlaying = true;
    store.add_emote(botge_storage::CatalogEditor::system(GUILD), overlay)?;
    let mut application = Application::new(
      botge_domain::providers::Providers {
        seven_added: true,
        ..Default::default()
      },
      Arc::clone(&store),
    )?;
    application.use_provider_fixture(server.origin.clone());
    let application = Arc::new(application);
    let client = AnalysisClient::new(&server.origin, None)?;
    let commands = Commands::new(application, Some(server.origin.clone())).with_analysis(client);
    Ok((
      Self {
        _directory: directory,
        store,
        commands,
        server,
        answer,
        reply_status,
        recorded,
        discord,
      },
      start_idx,
      end_idx,
    ))
  }

  fn answer(&self, status: u16, body: Value) -> Result<()> {
    *self
      .answer
      .lock()
      .map_err(|_error| anyhow::anyhow!("poisoned"))? = (status, body);
    Ok(())
  }

  async fn evaluate(&self, options: Value) -> Result<WorldlineReply> {
    let client = self
      .commands
      .analysis
      .as_ref()
      .context("analysis client missing")?;
    let options: Vec<CommandDataOption> = serde_json::from_value(options)?;
    self
      .commands
      .evaluate_path(client, &options, Some(GUILD), NonZeroU64::new(7))
      .await
  }
}

#[tokio::test]
async fn renders_strip_animated_webp_with_diagram_and_ephemeral_errors() -> Result<()> {
  let (mut fx, start_idx, end_idx) = Fixture::new().await?;
  let http = http_for(&fx.server);

  // Default mode (animate omitted -> animated WebP) without diagram.
  fx.commands
    .respond(
      &http,
      interaction(
        &json!([
          {"name": "start", "type": 3, "value": "Alpha"},
          {"name": "end", "type": 3, "value": "Gamma"},
          {"name": "slices", "type": 4, "value": 2}
        ]),
        8 * 1024 * 1024,
      )?,
    )
    .await?;
  let (kind, default_edit_bytes) = fx.discord.recv().await.context("default animate edit")?;
  assert_eq!(kind, "edit");
  assert!(String::from_utf8_lossy(&default_edit_bytes).contains("path-emote.webp"));
  let reqs = fx
    .recorded
    .lock()
    .map_or_else(|_| Vec::new(), |r| r.clone());
  assert_eq!(reqs.len(), 1);

  // Explicit strip mode + diagram attachment.
  if let Ok(mut ans) = fx.answer.lock() {
    *ans = (200, default_answer(start_idx, end_idx, true));
  }
  fx.commands
    .respond(
      &http,
      interaction(
        &json!([
          {"name": "start", "type": 3, "value": "Alpha"},
          {"name": "end", "type": 3, "value": "Gamma"},
          {"name": "slices", "type": 4, "value": 2},
          {"name": "animate", "type": 5, "value": false},
          {"name": "diagram", "type": 5, "value": true}
        ]),
        8 * 1024 * 1024,
      )?,
    )
    .await?;
  let (k1, edit_bytes) = fx.discord.recv().await.context("strip edit")?;
  let (k2, reply_bytes) = fx.discord.recv().await.context("diagram reply")?;
  assert_eq!((k1, k2), ("edit", "reply"));
  let edit_text = String::from_utf8_lossy(&edit_bytes);
  let reply_text = String::from_utf8_lossy(&reply_bytes);
  assert!(!edit_text.contains("path-emote.webp"));
  assert!(edit_text.contains("emotes.png") || edit_text.contains("emotes.webp"));
  assert!(reply_text.contains("worldline-analysis.png"));

  // Sidecar error deletes deferred placeholder and replies ephemerally with zero fallback.
  if let Ok(mut ans) = fx.answer.lock() {
    *ans = (503, json!({"detail": "offline"}));
  }
  fx.commands
    .respond(
      &http,
      interaction(
        &json!([
          {"name": "start", "type": 3, "value": "Alpha"},
          {"name": "end", "type": 3, "value": "Gamma"}
        ]),
        8 * 1024 * 1024,
      )?,
    )
    .await?;
  let (d1, _) = fx.discord.recv().await.context("delete")?;
  let (d2, body) = fx.discord.recv().await.context("followup")?;
  assert_eq!((d1, d2), ("delete", "followup"));
  assert!(String::from_utf8_lossy(&body).contains("analysis sidecar is unavailable"));
  Ok(())
}

#[tokio::test]
async fn diagram_reply_falls_back_to_followup_and_dispatch_falls_through() -> Result<()> {
  let (mut fx, start_idx, end_idx) = Fixture::new().await?;
  let http = http_for(&fx.server);
  fx.answer(200, stiff_answer(start_idx, end_idx))?;
  if let Ok(mut code) = fx.reply_status.lock() {
    *code = 403;
  }

  fx.commands
    .respond(
      &http,
      interaction(
        &json!([
          {"name": "start", "type": 3, "value": "Alpha"},
          {"name": "end", "type": 3, "value": "Gamma"},
          {"name": "slices", "type": 4, "value": 2},
          {"name": "horizon", "type": 4, "value": 3},
          {"name": "omega", "type": 3, "value": "2"},
          {"name": "animate", "type": 5, "value": true},
          {"name": "diagram", "type": 5, "value": true},
          {"name": "size", "type": 4, "value": 1}
        ]),
        8 * 1024 * 1024,
      )?,
    )
    .await?;
  let (e1, _) = fx.discord.recv().await.context("fallback edit")?;
  let (e2, followup_bytes) = fx.discord.recv().await.context("diagram followup")?;
  assert_eq!((e1, e2), ("edit", "followup"));
  assert!(String::from_utf8_lossy(&followup_bytes).contains("worldline-analysis.png"));

  // Non-/path-emote command still routes past `self.analysis` dispatch.
  let non_analysis: CommandInteraction = serde_json::from_value(json!({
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
      "name": "emote-shortcuts",
      "type": 1,
      "options": [{"name": "emotes", "type": 3, "value": "Alpha"}]
    }
  }))?;
  fx.commands.respond(&http, non_analysis).await?;
  let (k, body) = fx.discord.recv().await.context("non-analysis edit")?;
  assert_eq!(k, "edit");
  assert!(String::from_utf8_lossy(&body).contains("Alpha"));

  Ok(())
}

#[tokio::test]
async fn validates_options_pool_sidecar_errors_and_settle() -> Result<()> {
  let (fx, _start_idx, _end_idx) = Fixture::new().await?;

  for (options, expected) in [
    (json!([]), "Choose two emotes"),
    (
      json!([{"name": "start", "type": 3, "value": "Alpha"}]),
      "Choose two emotes",
    ),
    (
      json!([
        {"name": "start", "type": 3, "value": "Alpha"},
        {"name": "end", "type": 3, "value": "Gamma"},
        {"name": "slices", "type": 4, "value": 99}
      ]),
      "slices",
    ),
    (
      json!([
        {"name": "start", "type": 3, "value": "Alpha"},
        {"name": "end", "type": 3, "value": "Gamma"},
        {"name": "horizon", "type": 4, "value": 9}
      ]),
      "horizon",
    ),
    (
      json!([
        {"name": "start", "type": 3, "value": "Alpha"},
        {"name": "end", "type": 3, "value": "Gamma"},
        {"name": "omega", "type": 3, "value": "3"}
      ]),
      "Choose `omega`",
    ),
    (
      json!([
        {"name": "start", "type": 3, "value": "Alpha"},
        {"name": "end", "type": 3, "value": "Gamma"},
        {"name": "size", "type": 4, "value": 9}
      ]),
      "size",
    ),
    (
      json!([
        {"name": "start", "type": 3, "value": "MissingStart"},
        {"name": "end", "type": 3, "value": "Gamma"}
      ]),
      "MissingStart",
    ),
    (
      json!([
        {"name": "start", "type": 3, "value": "Alpha"},
        {"name": "end", "type": 3, "value": "MissingEnd"}
      ]),
      "MissingEnd",
    ),
    (
      json!([
        {"name": "start", "type": 3, "value": "Alpha"},
        {"name": "end", "type": 3, "value": "OverlayHat"}
      ]),
      "non-overlay emotes",
    ),
  ] {
    let reply = fx.evaluate(options).await?;
    assert!(
      matches!(&reply, WorldlineReply::Failed(msg) if msg.contains(expected)),
      "expected {expected} in {reply:?}"
    );
  }

  for (status, body, expected) in [
    (400, json!({"detail": "bad"}), AnalysisError::Refused),
    (503, json!({"detail": "down"}), AnalysisError::Unavailable),
    (200, json!({"unexpected": true}), AnalysisError::Invalid),
  ] {
    fx.answer(status, body)?;
    let reply = fx
      .evaluate(json!([
        {"name": "start", "type": 3, "value": "Alpha"},
        {"name": "end", "type": 3, "value": "Gamma"}
      ]))
      .await?;
    assert!(
      matches!(&reply, WorldlineReply::Failed(msg) if msg == &expected.to_string()),
      "expected {expected} in {reply:?}"
    );
  }
  assert_eq!(outcome_metric(AnalysisError::Busy), AnalysisOutcome::Busy);
  Ok(())
}

#[tokio::test]
async fn handles_saturated_render_too_few_and_settle() -> Result<()> {
  let (fx, start_idx, end_idx) = Fixture::new().await?;

  // Answer::Text when compose slots are saturated.
  fx.answer(200, default_answer(start_idx, end_idx, false))?;
  let busy_render = fx.commands.application.reserve_render_fixture().await?;
  let saturated = fx
    .evaluate(json!([
      {"name": "start", "type": 3, "value": "Alpha"},
      {"name": "end", "type": 3, "value": "Gamma"},
      {"name": "slices", "type": 4, "value": 2}
    ]))
    .await?;
  assert!(
    matches!(&saturated, WorldlineReply::Failed(msg) if msg.contains("rendering a few too many")),
    "unexpected saturated reply: {saturated:?}"
  );
  drop(busy_render);

  // TooFew base emotes triggers AnalysisOutcome::TooFew.
  for name in ["Alpha", "Beta"] {
    let mut list = fx.store.added_emotes(GUILD)?;
    list.retain(|emote| emote.name == name);
    for emote in list {
      fx.store
        .remove_emote(botge_storage::CatalogEditor::system(GUILD), &emote.id)?;
    }
  }
  let too_few = fx
    .evaluate(json!([
      {"name": "start", "type": 3, "value": "Gamma"},
      {"name": "end", "type": 3, "value": "Gamma"}
    ]))
    .await?;
  assert!(matches!(too_few, WorldlineReply::Failed(msg) if msg.contains("at least 2")));
  assert!(
    fx.commands
      .application
      .render_metrics()
      .contains("botge_analysis_requests_total{outcome=\"too_few\"} 1")
  );

  // `settle` upload limit and timeout branches.
  let over_bytes = settle(
    Ok(Ok(WorldlineReply::Rendered {
      bytes: vec![0; 101],
      filename: "path-emote.webp",
      diagram_png: None,
      caption: "cap".into(),
    })),
    100,
  );
  assert!(matches!(over_bytes, WorldlineReply::Failed(msg) if msg.contains("upload limit")));

  let over_diagram = settle(
    Ok(Ok(WorldlineReply::Rendered {
      bytes: vec![0; 10],
      filename: "path-emote.webp",
      diagram_png: Some(vec![0; 101]),
      caption: "cap".into(),
    })),
    100,
  );
  assert!(matches!(over_diagram, WorldlineReply::Failed(msg) if msg.contains("upload limit")));

  let elapsed1 = tokio::time::timeout(std::time::Duration::ZERO, std::future::pending::<()>())
    .await
    .err()
    .context("elapsed1")?;
  assert!(matches!(
    settle(Err(elapsed1), 100),
    WorldlineReply::Failed(msg) if msg == TIMED_OUT
  ));

  let elapsed2 = tokio::time::timeout(std::time::Duration::ZERO, std::future::pending::<()>())
    .await
    .err()
    .context("elapsed2")?;
  assert!(matches!(
    settle(Ok(Err(anyhow::Error::new(elapsed2))), 100),
    WorldlineReply::Failed(msg) if msg == TIMED_OUT
  ));
  assert!(matches!(
    settle(Ok(Err(anyhow::anyhow!("boom"))), 100),
    WorldlineReply::Failed(msg) if msg == FAILED
  ));

  Ok(())
}
