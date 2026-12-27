//! Exercises `/react-emote` against loopback sidecar, media, and Discord fixtures.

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
  huckel_answer: Arc<Mutex<(u16, Value)>>,
  grover_answer: Arc<Mutex<Option<(u16, Value)>>>,
  reply_status: Arc<Mutex<u16>>,
  recorded: Arc<Mutex<Vec<Value>>>,
  discord: mpsc::UnboundedReceiver<(&'static str, Bytes)>,
}

const GUILD: NonZeroU64 = NonZeroU64::MIN;

fn default_answer() -> Value {
  json!({
    "outcome": "reacted",
    "reaction_id": "diels_alder",
    "reaction_name": "Diels-Alder [4+2] cycloaddition",
    "condition_used": "heat",
    "substrate_a_name": "1,3-butadiene",
    "substrate_b_name": "maleic anhydride",
    "product_smiles": "O=C1OC(=O)C2CC=CCC12",
    "product_formula": "C8H8O3",
    "product_mw": 152.15,
    "product_ihd": 5,
    "delta_rings": 1,
    "delta_pi": -2,
    "inchi_key": "KEY123",
    "base_index": 2,
    "overlay_index": 0,
    "diagram_png_b64": SAMPLE_PNG_B64
  })
}

fn interaction(options: &Value, limit: usize) -> Result<CommandInteraction> {
  interaction_sub(CLASSICAL, options, limit)
}

fn interaction_sub(sub: &str, options: &Value, limit: usize) -> Result<CommandInteraction> {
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
      "options": [{"name": sub, "type": 1, "options": options}]
    }
  }))?)
}

fn default_huckel_answer(trotter_steps: u8, shots: u16) -> Value {
  json!({
    "mode": "huckel4",
    "qubits": 4,
    "trotter_steps": trotter_steps,
    "shots": shots,
    "site_densities": [0.5, 0.5, 0.5, 0.5],
    "total_electrons": 2.0
  })
}

struct RouterState {
  pixel: Vec<u8>,
  answer: Arc<Mutex<(u16, Value)>>,
  huckel_answer: Arc<Mutex<(u16, Value)>>,
  grover_answer: Arc<Mutex<Option<(u16, Value)>>>,
  recorded: Arc<Mutex<Vec<Value>>>,
  reply_status: Arc<Mutex<u16>>,
  calls: mpsc::UnboundedSender<(&'static str, Bytes)>,
}

fn quantum_routes(
  grover_answer: Arc<Mutex<Option<(u16, Value)>>>,
  huckel_answer: Arc<Mutex<(u16, Value)>>,
) -> Router {
  Router::new()
    .route(
      "/v1/grover-mask",
      post(move |Json(body): Json<Value>| {
        let override_reply = Arc::clone(&grover_answer);
        async move {
          if let Some((status, payload)) = override_reply.lock().ok().and_then(|g| g.clone()) {
            return (
              StatusCode::from_u16(status).unwrap_or(StatusCode::INTERNAL_SERVER_ERROR),
              Json(payload),
            );
          }
          let mask =
            u32::try_from(body.get("mask").and_then(Value::as_u64).unwrap_or(0)).unwrap_or(0);
          let index = mask.trailing_zeros();
          let iterations = botge_quantum::grover_iterations(mask.count_ones());
          (
            StatusCode::OK,
            Json(json!({
              "mode": "grover_mask",
              "qubits": 5,
              "iterations": iterations,
              "index": index
            })),
          )
        }
      }),
    )
    .route(
      "/v1/huckel4",
      post(move |Json(body): Json<Value>| {
        let reply = Arc::clone(&huckel_answer);
        async move {
          let (status, mut payload) = reply
            .lock()
            .map_or((500, Value::Null), |guard| guard.clone());
          if status == 200
            && let Some(obj) = payload.as_object_mut()
          {
            if let Some(steps) = body.get("trotter_steps").cloned() {
              obj.insert("trotter_steps".into(), steps);
            }
            if let Some(shots) = body.get("shots").cloned() {
              obj.insert("shots".into(), shots);
            }
          }
          (
            StatusCode::from_u16(status).unwrap_or(StatusCode::INTERNAL_SERVER_ERROR),
            Json(payload),
          )
        }
      }),
    )
}

fn fixture_router(state: RouterState) -> Router {
  let RouterState {
    pixel,
    answer,
    huckel_answer,
    grover_answer,
    recorded,
    reply_status,
    calls,
  } = state;
  let (edits, deletes, replies) = (calls.clone(), calls.clone(), calls.clone());
  quantum_routes(grover_answer, huckel_answer)
    .route(
      "/v1/react",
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
  async fn new() -> Result<Self> {
    Self::with_quantum(true).await
  }

  async fn with_quantum(enable_quantum: bool) -> Result<Self> {
    let pixel = crate::tests::png_pixel()?;
    let answer = Arc::new(Mutex::new((200, default_answer())));
    let huckel_answer = Arc::new(Mutex::new((200, default_huckel_answer(2, 256))));
    let grover_answer = Arc::new(Mutex::new(None));
    let reply_status = Arc::new(Mutex::new(200));
    let recorded = Arc::new(Mutex::new(Vec::new()));
    let (calls, discord) = mpsc::unbounded_channel();
    let server = TestServer::start(fixture_router(RouterState {
      pixel,
      answer: Arc::clone(&answer),
      huckel_answer: Arc::clone(&huckel_answer),
      grover_answer: Arc::clone(&grover_answer),
      recorded: Arc::clone(&recorded),
      reply_status: Arc::clone(&reply_status),
      calls,
    }))
    .await?;
    let directory = tempfile::tempdir()?;
    let store = Arc::new(crate::storage::Store::open(
      &directory.path().join("botge.redb"),
    )?);
    for (name, emote_id, overlaying) in [
      ("Alpha", "1", false),
      ("Beta", "2", false),
      ("Gamma", "3", false),
      ("Hat", "4", true),
      ("Glasses", "5", true),
    ] {
      let mut emote = example(name, emote_id);
      emote.overlaying = overlaying;
      store.add_emote(botge_storage::CatalogEditor::system(GUILD), emote)?;
    }
    let mut application = Application::new(
      botge_domain::providers::Providers {
        seven_added: true,
        ..Default::default()
      },
      Arc::clone(&store),
    )?;
    application.use_provider_fixture(server.origin.clone());
    let mut commands = Commands::new(Arc::new(application), Some(server.origin.clone()))
      .with_chemistry(ChemistryClient::new(&server.origin, None)?);
    if enable_quantum {
      commands = commands.with_quantum(QuantumClient::new(&server.origin, None)?);
    }
    Ok(Self {
      _directory: directory,
      store,
      commands,
      server,
      answer,
      huckel_answer,
      grover_answer,
      reply_status,
      recorded,
      discord,
    })
  }

  fn reply_status(&self, status: u16) -> Result<()> {
    *self
      .reply_status
      .lock()
      .map_err(|_error| anyhow::anyhow!("poisoned"))? = status;
    Ok(())
  }

  fn answer(&self, status: u16, body: Value) -> Result<()> {
    *self
      .answer
      .lock()
      .map_err(|_error| anyhow::anyhow!("poisoned"))? = (status, body);
    Ok(())
  }

  fn application_metrics(&self) -> &botge_app::Metrics {
    self.commands.application.metrics()
  }

  async fn react(&self, options: Value) -> Result<Reaction> {
    self.react_sub(CLASSICAL, options).await
  }

  async fn react_sub(&self, sub: &str, options: Value) -> Result<Reaction> {
    let client = self
      .commands
      .chemistry
      .as_ref()
      .context("chemistry client missing")?;
    let wrapped: Vec<CommandDataOption> =
      serde_json::from_value(json!([{"name": sub, "type": 1, "options": options}]))?;
    self
      .commands
      .react(client, &wrapped, Some(GUILD), NonZeroU64::new(7))
      .await
  }
}

#[tokio::test]
async fn reacts_two_emotes_and_edits_discord_with_or_without_diagram() -> Result<()> {
  let mut fixture = Fixture::new().await?;
  let http = http_for(&fixture.server);

  fixture
    .commands
    .respond(
      &http,
      interaction(
        &json!([
          {"name": "reactant_a", "type": 3, "value": "Alpha"},
          {"name": "reactant_b", "type": 3, "value": "Beta"},
          {"name": "condition", "type": 3, "value": "heat"},
          {"name": "size", "type": 4, "value": 2}
        ]),
        10_485_760,
      )?,
    )
    .await?;
  let edit_with_diagram = fixture.discord.recv().await.context("missing edit")?;
  assert_eq!(edit_with_diagram.0, "edit");
  let payload_with_diagram = String::from_utf8_lossy(&edit_with_diagram.1);
  assert!(!payload_with_diagram.contains("reaction.png"));
  assert!(payload_with_diagram.contains("`Alpha` (1,3-butadiene)"));
  assert!(payload_with_diagram.contains("`Gamma` + `Glasses`"));

  let reply_with_diagram = fixture.discord.recv().await.context("missing reply")?;
  assert_eq!(reply_with_diagram.0, "reply");
  let reply_payload = String::from_utf8_lossy(&reply_with_diagram.1);
  assert!(reply_payload.contains("reaction.png"));
  assert!(reply_payload.contains("\"message_id\":\"77\""));
  assert!(reply_payload.contains("\"replied_user\":false"));

  let mut plain_answer = default_answer();
  if let Some(obj) = plain_answer.as_object_mut() {
    obj.insert("diagram_png_b64".into(), Value::Null);
  }
  fixture.answer(200, plain_answer)?;
  fixture
    .commands
    .respond(
      &http,
      interaction(
        &json!([
          {"name": "reactant_a", "type": 3, "value": "Alpha"},
          {"name": "reactant_b", "type": 3, "value": "Beta"},
          {"name": "diagram", "type": 5, "value": false}
        ]),
        10_485_760,
      )?,
    )
    .await?;
  let edit_without_diagram = fixture.discord.recv().await.context("missing plain edit")?;
  assert_eq!(edit_without_diagram.0, "edit");
  let payload_without_diagram = String::from_utf8_lossy(&edit_without_diagram.1);
  assert!(!payload_without_diagram.contains("reaction.png"));
  std::assert_matches!(
    fixture.discord.try_recv(),
    Err(mpsc::error::TryRecvError::Empty)
  );

  let recorded = fixture
    .recorded
    .lock()
    .map_or_else(|poison| poison.into_inner().clone(), |guard| guard.clone());
  assert_eq!(recorded.len(), 2);
  assert_eq!(
    recorded
      .first()
      .and_then(|body| body.get("exclude_base_indices")),
    Some(&json!([0, 1]))
  );
  Ok(())
}

#[tokio::test]
async fn diagram_reply_falls_back_to_followup_and_propagates_http_errors() -> Result<()> {
  let mut fixture = Fixture::new().await?;
  let http = http_for(&fixture.server);

  fixture.reply_status(403)?;
  fixture
    .commands
    .respond(
      &http,
      interaction(
        &json!([
          {"name": "reactant_a", "type": 3, "value": "Alpha"},
          {"name": "reactant_b", "type": 3, "value": "Beta"}
        ]),
        10_485_760,
      )?,
    )
    .await?;
  let fallback_edit = fixture
    .discord
    .recv()
    .await
    .context("missing fallback edit")?;
  assert_eq!(fallback_edit.0, "edit");
  assert!(!String::from_utf8_lossy(&fallback_edit.1).contains("reaction.png"));
  let fallback_followup = fixture
    .discord
    .recv()
    .await
    .context("missing fallback followup")?;
  assert_eq!(fallback_followup.0, "followup");
  assert!(String::from_utf8_lossy(&fallback_followup.1).contains("reaction.png"));

  let unmatched = TestServer::start(Router::new()).await?;
  let client = fixture
    .commands
    .chemistry
    .as_ref()
    .context("chemistry client missing")?;
  std::assert_matches!(
    fixture
      .commands
      .respond_chemistry(
        &http_for(&unmatched),
        &interaction(
          &json!([
            {"name": "reactant_a", "type": 3, "value": "Alpha"},
            {"name": "reactant_b", "type": 3, "value": "Beta"}
          ]),
          10_485_760,
        )?,
        client,
      )
      .await,
    Err(_)
  );
  Ok(())
}

#[tokio::test]
async fn no_reaction_and_failures_send_ephemeral_followup_and_delete_deferred() -> Result<()> {
  let mut fixture = Fixture::new().await?;
  fixture.answer(
    200,
    json!({
      "outcome": "no_reaction",
      "substrate_a_name": "1,3-butadiene",
      "substrate_a_group": "conjugated diene",
      "substrate_b_name": "maleic anhydride",
      "substrate_b_group": "cyclic dienophile",
      "reason": "Incompatible under acid.",
      "hint_condition": "heat",
      "hint_reaction": "Diels-Alder"
    }),
  )?;
  let http = http_for(&fixture.server);
  fixture
    .commands
    .respond(
      &http,
      interaction(
        &json!([
          {"name": "reactant_a", "type": 3, "value": "Alpha"},
          {"name": "reactant_b", "type": 3, "value": "Beta"},
          {"name": "condition", "type": 3, "value": "acid"}
        ]),
        10_485_760,
      )?,
    )
    .await?;
  let first = fixture.discord.recv().await.context("missing delete")?;
  let second = fixture.discord.recv().await.context("missing followup")?;
  assert_eq!(first.0, "delete");
  assert_eq!(second.0, "followup");
  assert!(String::from_utf8_lossy(&second.1).contains("\"flags\":64"));
  let metrics = fixture.commands.application.render_metrics();
  assert!(metrics.contains("botge_chemistry_reactions_total{outcome=\"no_reaction\"} 1"));
  Ok(())
}

#[tokio::test]
async fn validates_options_catalogs_sidecar_errors_and_render_limits() -> Result<()> {
  let fixture = Fixture::new().await?;

  for (options, expected) in [
    (json!([]), "Choose two emotes"),
    (
      json!([{"name": "reactant_a", "type": 3, "value": "Alpha"}]),
      "Choose two emotes",
    ),
    (
      json!([
        {"name": "reactant_a", "type": 3, "value": "Alpha"},
        {"name": "reactant_b", "type": 3, "value": "Beta"},
        {"name": "condition", "type": 3, "value": "plasma"}
      ]),
      "Choose `condition` from",
    ),
    (
      json!([
        {"name": "reactant_a", "type": 3, "value": "UnknownEmote"},
        {"name": "reactant_b", "type": 3, "value": "Beta"}
      ]),
      "UnknownEmote",
    ),
    (
      json!([
        {"name": "reactant_a", "type": 3, "value": "Alpha"},
        {"name": "reactant_b", "type": 3, "value": "UnknownB"}
      ]),
      "UnknownB",
    ),
    (
      json!([
        {"name": "reactant_a", "type": 3, "value": "Alpha"},
        {"name": "reactant_b", "type": 3, "value": "Beta"},
        {"name": "size", "type": 4, "value": 9}
      ]),
      "1 to 4",
    ),
  ] {
    let outcome = fixture.react(options).await?;
    assert!(
      matches!(&outcome, Reaction::Failed(msg) if msg.contains(expected)),
      "expected {expected} in {outcome:?}"
    );
  }

  for (status, body, expected_metric) in [
    (401, json!({}), ChemError::Refused),
    (503, json!({}), ChemError::Unavailable),
    (200, json!({"bad": "shape"}), ChemError::Invalid),
  ] {
    fixture.answer(status, body)?;
    let res = fixture
      .react(json!([
        {"name": "reactant_a", "type": 3, "value": "Alpha"},
        {"name": "reactant_b", "type": 3, "value": "Beta"}
      ]))
      .await?;
    assert_eq!(res_reason(&res), Some(expected_metric.to_string().as_str()));
  }
  assert_eq!(outcome_metric(ChemError::Busy), ChemistryOutcome::Busy);

  // Answer::Text when compose slots are saturated.
  fixture.answer(200, default_answer())?;
  let busy_render = fixture
    .commands
    .application
    .reserve_render_fixture()
    .await?;
  let busy_res = fixture
    .react(json!([
      {"name": "reactant_a", "type": 3, "value": "Alpha"},
      {"name": "reactant_b", "type": 3, "value": "Beta"}
    ]))
    .await?;
  assert!(matches!(busy_res, Reaction::Failed(msg) if msg.contains("rendering a few too many")));
  drop(busy_render);

  // TooFew overlays triggers ChemistryOutcome::TooFew.
  for name in ["Hat", "Glasses"] {
    let mut list = fixture.store.added_emotes(GUILD)?;
    list.retain(|emote| emote.name == name);
    for emote in list {
      fixture
        .store
        .remove_emote(botge_storage::CatalogEditor::system(GUILD), &emote.id)?;
    }
  }
  let too_few = fixture
    .react(json!([
      {"name": "reactant_a", "type": 3, "value": "Alpha"},
      {"name": "reactant_b", "type": 3, "value": "Beta"}
    ]))
    .await?;
  assert!(matches!(too_few, Reaction::Failed(msg) if msg.contains("overlay pool")));
  assert!(
    fixture
      .commands
      .application
      .render_metrics()
      .contains("botge_chemistry_reactions_total{outcome=\"too_few\"} 1")
  );
  Ok(())
}

#[tokio::test]
async fn settle_handles_limits_and_timeouts() -> Result<()> {
  let ok_plain = Reaction::Reacted {
    bytes: vec![0; 50],
    filename: "emote.png",
    diagram_png: None,
    caption: "cap".into(),
  };
  assert!(matches!(
    settle(Ok(Ok(ok_plain)), 50),
    Reaction::Reacted { .. }
  ));

  let ok_split = Reaction::Reacted {
    bytes: vec![0; 80],
    filename: "emote.png",
    diagram_png: Some(vec![0; 80]),
    caption: "cap".into(),
  };
  assert!(matches!(
    settle(Ok(Ok(ok_split)), 100),
    Reaction::Reacted { .. }
  ));

  let over_emote = settle(
    Ok(Ok(Reaction::Reacted {
      bytes: vec![0; 121],
      filename: "emote.png",
      diagram_png: Some(vec![0; 50]),
      caption: "cap".into(),
    })),
    120,
  );
  assert!(matches!(over_emote, Reaction::Failed(msg) if msg.contains("upload limit")));

  let over_diagram = settle(
    Ok(Ok(Reaction::Reacted {
      bytes: vec![0; 50],
      filename: "emote.png",
      diagram_png: Some(vec![0; 121]),
      caption: "cap".into(),
    })),
    120,
  );
  assert!(matches!(over_diagram, Reaction::Failed(msg) if msg.contains("upload limit")));

  let elapsed = tokio::time::timeout(std::time::Duration::ZERO, std::future::pending::<()>())
    .await
    .err()
    .context("pending future completed")?;
  assert_eq!(res_reason(&settle(Err(elapsed), 100)), Some(TIMED_OUT));

  let elapsed2 = tokio::time::timeout(std::time::Duration::ZERO, std::future::pending::<()>())
    .await
    .err()
    .context("pending future completed")?;
  assert_eq!(
    res_reason(&settle(Ok(Err(anyhow::Error::new(elapsed2))), 100)),
    Some(TIMED_OUT)
  );

  assert_eq!(
    res_reason(&settle(Ok(Err(anyhow::anyhow!("boom"))), 100)),
    Some(FAILED)
  );
  Ok(())
}

fn res_reason(reaction: &Reaction) -> Option<&str> {
  match reaction {
    Reaction::Failed(reason) => Some(reason.as_str()),
    Reaction::Reacted { .. } => None,
  }
}

fn add_reactive_fixtures(store: &crate::storage::Store) -> Result<()> {
  let same_bucket_id = (0..1000)
    .map(|i| format!("dup-{i}"))
    .find(|id| substrate_index(id) == substrate_index("e26"))
    .context("matching bucket id")?;
  for (name, id) in [
    ("Diene", "e26"),
    ("DieneTwo", same_bucket_id.as_str()),
    ("Dienophile", "e40"),
  ] {
    store.add_emote(
      botge_storage::CatalogEditor::system(GUILD),
      example(name, id),
    )?;
  }
  Ok(())
}

#[tokio::test]
async fn quantum_subcommand_supports_optional_reactants() -> Result<()> {
  let mut fixture = Fixture::new().await?;
  add_reactive_fixtures(&fixture.store)?;
  let mut answer = default_answer();
  if let Some(obj) = answer.as_object_mut() {
    obj.insert("base_index".into(), json!(5));
  }
  fixture.answer(200, answer)?;

  // Both reactants omitted -> Grover-5 picks compatible pair + Hückel-4 attaches overlay.
  let both_omitted = fixture
    .react_sub(
      QUANTUM,
      json!([
        {"name": "condition", "type": 3, "value": "heat"},
        {"name": "trotter_steps", "type": 4, "value": 3}
      ]),
    )
    .await?;
  assert!(
    matches!(&both_omitted, Reaction::Reacted { caption, .. } if caption.contains("Grover-5") && caption.contains("Hückel-4 (s=3, Δε=")),
    "unexpected outcome: {both_omitted:?}"
  );

  // One reactant omitted (each side).
  let omit_b = fixture
    .react_sub(
      QUANTUM,
      json!([
        {"name": "reactant_a", "type": 3, "value": "Diene"},
        {"name": "condition", "type": 3, "value": "heat"}
      ]),
    )
    .await?;
  assert!(matches!(&omit_b, Reaction::Reacted { caption, .. } if caption.contains("Grover-5")));

  let omit_a = fixture
    .react_sub(
      QUANTUM,
      json!([
        {"name": "reactant_b", "type": 3, "value": "Dienophile"},
        {"name": "condition", "type": 3, "value": "heat"}
      ]),
    )
    .await?;
  assert!(matches!(&omit_a, Reaction::Reacted { caption, .. } if caption.contains("Grover-5")));

  // Both reactants provided -> skips Grover-5, still runs Hückel-4.
  let both_given = fixture
    .react_sub(
      QUANTUM,
      json!([
        {"name": "reactant_a", "type": 3, "value": "Diene"},
        {"name": "reactant_b", "type": 3, "value": "Dienophile"}
      ]),
    )
    .await?;
  assert!(
    matches!(&both_given, Reaction::Reacted { caption, .. } if !caption.contains("Grover-5") && caption.contains("Hückel-4 (s=2, Δε=")),
    "unexpected outcome: {both_given:?}"
  );

  // End-to-end Discord response sends quantum_huckel to chemistry sidecar.
  let http = http_for(&fixture.server);
  fixture
    .commands
    .respond(
      &http,
      interaction_sub(
        QUANTUM,
        &json!([
          {"name": "reactant_a", "type": 3, "value": "Diene"},
          {"name": "reactant_b", "type": 3, "value": "Dienophile"}
        ]),
        10_485_760,
      )?,
    )
    .await?;
  let edit = fixture
    .discord
    .recv()
    .await
    .context("missing quantum edit")?;
  assert_eq!(edit.0, "edit");
  let recorded = fixture
    .recorded
    .lock()
    .map_or_else(|poison| poison.into_inner().clone(), |guard| guard.clone());
  assert!(
    recorded
      .iter()
      .any(|body| body.get("quantum_huckel").is_some_and(Value::is_object))
  );
  Ok(())
}

#[tokio::test]
async fn quantum_subcommand_fails_closed_on_errors_and_missing_config() -> Result<()> {
  let fixture = Fixture::new().await?;
  add_reactive_fixtures(&fixture.store)?;

  let client = fixture
    .commands
    .chemistry
    .as_ref()
    .context("chemistry client missing")?;
  let empty = fixture
    .commands
    .react(client, &[], Some(GUILD), NonZeroU64::new(7))
    .await?;
  assert!(matches!(empty, Reaction::Failed(msg) if msg.contains("subcommand")));

  let no_q = Fixture::with_quantum(false).await?;
  let unavail = no_q.react_sub(QUANTUM, json!([])).await?;
  assert!(matches!(unavail, Reaction::Failed(msg) if msg.contains("isn't configured")));

  let bad_steps = fixture
    .react_sub(
      QUANTUM,
      json!([{"name": "trotter_steps", "type": 4, "value": 9}]),
    )
    .await?;
  assert!(matches!(bad_steps, Reaction::Failed(msg) if msg.contains("trotter_steps")));

  let no_partner = fixture
    .react_sub(
      QUANTUM,
      json!([
        {"name": "reactant_a", "type": 3, "value": "Diene"},
        {"name": "condition", "type": 3, "value": "palladium"}
      ]),
    )
    .await?;
  assert!(matches!(no_partner, Reaction::Failed(msg) if msg.contains("compatible")));

  let missing_a = fixture
    .react_sub(
      QUANTUM,
      json!([{"name": "reactant_a", "type": 3, "value": "Nope"}]),
    )
    .await?;
  assert!(matches!(missing_a, Reaction::Failed(msg) if msg.contains("Nope")));

  if let Ok(mut guard) = fixture.grover_answer.lock() {
    *guard = Some((503, json!({})));
  }
  let grover_fail = fixture
    .react_sub(
      QUANTUM,
      json!([
        {"name": "reactant_a", "type": 3, "value": "Diene"},
        {"name": "condition", "type": 3, "value": "heat"}
      ]),
    )
    .await?;
  assert_eq!(
    res_reason(&grover_fail),
    Some(QuantumError::Unavailable.to_string().as_str())
  );
  if let Ok(mut guard) = fixture.grover_answer.lock() {
    *guard = None;
  }

  if let Ok(mut guard) = fixture.huckel_answer.lock() {
    *guard = (503, json!({}));
  }
  let huckel_fail = fixture
    .react_sub(
      QUANTUM,
      json!([
        {"name": "reactant_a", "type": 3, "value": "Diene"},
        {"name": "reactant_b", "type": 3, "value": "Dienophile"}
      ]),
    )
    .await?;
  assert_eq!(
    res_reason(&huckel_fail),
    Some(QuantumError::Unavailable.to_string().as_str())
  );
  assert_eq!(
    quantum_outcome_metric(QuantumError::Exhausted),
    QuantumOutcome::Exhausted
  );
  assert_eq!(
    quantum_outcome_metric(QuantumError::Busy),
    QuantumOutcome::Busy
  );
  assert_eq!(
    quantum_outcome_metric(QuantumError::Refused),
    QuantumOutcome::Refused
  );
  assert_eq!(
    quantum_outcome_metric(QuantumError::Invalid),
    QuantumOutcome::Invalid
  );
  Ok(())
}

#[tokio::test]
async fn quantum_subcommand_covers_masks_and_missing_reactants() -> Result<()> {
  let fixture = Fixture::new().await?;
  add_reactive_fixtures(&fixture.store)?;

  // Exercise full 32-slot bucket mask capping and empty/small catalog errors.
  assert_eq!(bucket_mask(32, None), u32::MAX);
  assert_eq!(bucket_mask(32, Some(0)), u32::MAX - 1);
  assert_eq!(bucket_mask(3, Some(1)), 0b101);
  assert_eq!(bucket_mask(2, Some(5)), 0b11);
  assert_eq!(bucket_mask(1, Some(0)), 0);
  assert_eq!(bucket_mask(1, None), 0b1);

  // No compatible pair under palladium when only diene/dienophile exist.
  let no_pair = fixture
    .react_sub(
      QUANTUM,
      json!([{"name": "condition", "type": 3, "value": "palladium"}]),
    )
    .await?;
  assert!(matches!(no_pair, Reaction::Failed(msg) if msg.contains("No compatible pair")));

  // Missing reactant_b when reactant_a is omitted.
  let missing_b = fixture
    .react_sub(
      QUANTUM,
      json!([{"name": "reactant_b", "type": 3, "value": "NopeB"}]),
    )
    .await?;
  assert!(matches!(missing_b, Reaction::Failed(msg) if msg.contains("NopeB")));

  // Missing reactant_b when both are supplied.
  let missing_both_b = fixture
    .react_sub(
      QUANTUM,
      json!([
        {"name": "reactant_a", "type": 3, "value": "Diene"},
        {"name": "reactant_b", "type": 3, "value": "NopeB"}
      ]),
    )
    .await?;
  assert!(matches!(missing_both_b, Reaction::Failed(msg) if msg.contains("NopeB")));

  // Missing reactant_a when both are supplied.
  let missing_both_a = fixture
    .react_sub(
      QUANTUM,
      json!([
        {"name": "reactant_a", "type": 3, "value": "NopeA"},
        {"name": "reactant_b", "type": 3, "value": "Dienophile"}
      ]),
    )
    .await?;
  assert!(matches!(missing_both_a, Reaction::Failed(msg) if msg.contains("NopeA")));
  Ok(())
}

#[tokio::test]
async fn quantum_subcommand_covers_empty_buckets_options_and_small_pools() -> Result<()> {
  let fixture = Fixture::new().await?;
  add_reactive_fixtures(&fixture.store)?;

  // Exercise direct grover_pick empty-mask rejection.
  let metrics = fixture.application_metrics();
  let quantum = fixture
    .commands
    .quantum
    .as_ref()
    .context("quantum client missing")?;
  let catalog = fixture.commands.application.catalog(Some(GUILD)).await?;
  let mut search = BucketSearch::new(&catalog, quantum, Condition::Auto, metrics);
  assert_eq!(
    search.grover_pick(0).await,
    Err(QuantumError::Invalid.to_string())
  );
  if let Some(empty_idx) = (0..ATLAS_SIZE).find(|&i| {
    search
      .buckets
      .get(usize::from(i))
      .is_some_and(Vec::is_empty)
  }) && let Some(sub) = AtlasIndex::from_index(empty_idx)
  {
    assert!(matches!(
      search.pick_from_bucket(sub, None).await,
      Err(msg) if !msg.is_empty()
    ));
  }
  // Exercise bucket_catalog ID tie-breaking when two emotes share the same lowercase name.
  let same_name = (0..1000)
    .map(|i| format!("tie-{i}"))
    .find(|id| substrate_index(id) == substrate_index("e26"))
    .context("tie bucket id")?;
  let tied_catalog = botge_app::Catalog::new(
    vec![example("Diene", "e26"), example("diene", &same_name)],
    vec![],
  );
  let (tied_buckets, _) = bucket_catalog(&tied_catalog);
  assert!(
    tied_buckets
      .get(usize::from(substrate_index("e26").get()))
      .is_some_and(|b| b.len() == 2)
  );

  // Blank reactant names fall back to None (Grover-5 picks them) and negative trotter_steps fails.
  assert_eq!(
    parse_quantum_options(&serde_json::from_value::<Vec<CommandDataOption>>(json!([
      {"name": "reactant_a", "type": 3, "value": "   "},
      {"name": "reactant_b", "type": 3, "value": "   "}
    ]))?)
    .map(|p| (p.query_a, p.query_b, p.trotter_steps)),
    Ok((None, None, DEFAULT_TROTTER_STEPS))
  );
  assert!(matches!(
    parse_quantum_options(&serde_json::from_value::<Vec<CommandDataOption>>(json!([
      {"name": "trotter_steps", "type": 4, "value": -1}
    ]))?),
    Err(msg) if !msg.is_empty()
  ));

  // TooFew overlays fails closed in quantum mode before Grover/Hückel.
  for name in ["Hat", "Glasses"] {
    let mut list = fixture.store.added_emotes(GUILD)?;
    list.retain(|emote| emote.name == name);
    for emote in list {
      fixture
        .store
        .remove_emote(botge_storage::CatalogEditor::system(GUILD), &emote.id)?;
    }
  }
  let too_few = fixture.react_sub(QUANTUM, json!([])).await?;
  assert!(matches!(too_few, Reaction::Failed(msg) if msg.contains("overlay pool")));
  Ok(())
}
