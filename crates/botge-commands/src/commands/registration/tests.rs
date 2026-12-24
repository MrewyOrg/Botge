//! Exercises registration command behavior.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Fixture failures and assertion panics describe test failures"
)]

use std::assert_matches;

use anyhow::Context as _;
use serde_json::{Value, json};
use tokio::sync::mpsc::error::TryRecvError;

use super::*;

#[test]
fn exposes_registered_commands_and_clear_permissions() -> Result<()> {
  let commands = serde_json::to_value(definitions(&NAMES))?;
  for (index, expected) in NAMES.into_iter().enumerate() {
    assert_eq!(
      commands
        .pointer(&format!("/{index}/name"))
        .and_then(Value::as_str),
      Some(expected)
    );
  }
  assert_eq!(commands.as_array().map(Vec::len), Some(NAMES.len()));
  assert_eq!(
    commands.pointer("/3/options/0/autocomplete"),
    Some(&json!(true))
  );
  assert_eq!(commands.pointer("/5/type"), Some(&json!(3)));
  assert_eq!(commands.pointer("/6/type"), Some(&json!(3)));
  assert_eq!(commands.pointer("/2/integration_types"), Some(&json!([0])));
  assert_eq!(commands.pointer("/2/contexts"), Some(&json!([0])));
  assert_eq!(
    commands.pointer("/2/default_member_permissions"),
    Some(&json!("8"))
  );
  assert_eq!(
    commands.pointer("/0/options/0/required"),
    Some(&Value::Bool(true))
  );
  Ok(())
}

#[test]
fn registers_the_stack_subcommands_with_guild_context_and_autocomplete() -> Result<()> {
  let definitions = serde_json::to_value(definitions(&[stacks::NAME]))?;
  let command = definitions.pointer("/0").context("missing stack command")?;
  assert_eq!(command.get("contexts"), Some(&json!([0])));
  assert_eq!(command.get("integration_types"), Some(&json!([0])));
  for (index, name) in ["new", "list", "post"].into_iter().enumerate() {
    assert_eq!(
      command.pointer(&format!("/options/{index}/name")),
      Some(&json!(name))
    );
    assert_eq!(
      command.pointer(&format!("/options/{index}/type")),
      Some(&json!(1))
    );
  }
  assert_eq!(
    command.pointer("/options/2/options/0/required"),
    Some(&json!(true))
  );
  assert_eq!(
    command.pointer("/options/2/options/0/autocomplete"),
    Some(&json!(true))
  );
  Ok(())
}

#[test]
fn adds_bounded_quantum_options_only_when_configured() -> Result<()> {
  let commands = serde_json::to_value(definitions(&[NAMES[0], NAMES[1], NAMES[2], quantum::NAME]))?;
  assert_eq!(commands.as_array().map(Vec::len), Some(4));
  let quantum = commands.pointer("/3").cloned().unwrap_or_default();
  assert_eq!(quantum.get("name"), Some(&json!(quantum::NAME)));
  assert_eq!(quantum.get("contexts"), commands.pointer("/0/contexts"));
  assert_eq!(
    quantum.pointer("/options/0/name"),
    Some(&json!(quantum::PAIR))
  );
  assert_eq!(quantum.pointer("/options/0/type"), Some(&json!(1)));
  for (index, name, max) in [(0, "steps", 6), (1, "size", 4)] {
    let option = quantum
      .pointer(&format!("/options/0/options/{index}"))
      .cloned()
      .unwrap_or_default();
    assert_eq!(option.get("name"), Some(&json!(name)));
    assert_eq!(option.get("type"), Some(&json!(4)));
    assert_eq!(option.get("min_value"), Some(&json!(1)));
    assert_eq!(option.get("max_value"), Some(&json!(max)));
    assert_eq!(option.get("required"), Some(&json!(false)));
  }
  assert_eq!(
    quantum.pointer("/options/1/name"),
    Some(&json!(quantum::TALBOT))
  );
  assert_eq!(quantum.pointer("/options/1/type"), Some(&json!(1)));
  assert_eq!(
    quantum.pointer("/options/1/options/0/name"),
    Some(&json!("emote"))
  );
  assert_eq!(
    quantum.pointer("/options/1/options/0/required"),
    Some(&json!(true))
  );
  assert_eq!(
    quantum.pointer("/options/1/options/0/autocomplete"),
    Some(&json!(true))
  );
  assert_eq!(
    quantum.pointer("/options/1/options/1/name"),
    Some(&json!("tau"))
  );
  assert_eq!(
    quantum.pointer("/options/1/options/1/autocomplete"),
    Some(&json!(true))
  );
  assert_eq!(
    quantum.pointer("/options/1/options/2/name"),
    Some(&json!("diagram"))
  );
  assert_eq!(
    quantum.pointer("/options/1/options/3/name"),
    Some(&json!("size"))
  );
  Ok(())
}

#[test]
fn adds_chemistry_options_only_when_configured() -> Result<()> {
  let commands = serde_json::to_value(definitions(&[
    NAMES[0],
    NAMES[1],
    NAMES[2],
    chemistry::NAME,
  ]))?;
  assert_eq!(commands.as_array().map(Vec::len), Some(4));
  let chem = commands.pointer("/3").cloned().unwrap_or_default();
  assert_eq!(chem.get("name"), Some(&json!(chemistry::NAME)));
  assert_eq!(
    chem.pointer("/options/0/name"),
    Some(&json!(chemistry::CLASSICAL))
  );
  assert_eq!(chem.pointer("/options/0/type"), Some(&json!(1)));
  assert_eq!(
    chem.pointer("/options/0/options/0/name"),
    Some(&json!("reactant_a"))
  );
  assert_eq!(
    chem.pointer("/options/0/options/0/required"),
    Some(&json!(true))
  );
  assert_eq!(
    chem.pointer("/options/0/options/0/autocomplete"),
    Some(&json!(true))
  );
  assert_eq!(
    chem.pointer("/options/0/options/1/name"),
    Some(&json!("reactant_b"))
  );
  assert_eq!(
    chem.pointer("/options/0/options/2/name"),
    Some(&json!("condition"))
  );
  assert_eq!(
    chem.pointer("/options/0/options/2/autocomplete"),
    Some(&json!(true))
  );
  assert_eq!(
    chem.pointer("/options/0/options/2/choices"),
    Some(&json!([]))
  );
  assert_eq!(
    chem.pointer("/options/0/options/3/name"),
    Some(&json!("size"))
  );
  assert_eq!(
    chem.pointer("/options/0/options/4/name"),
    Some(&json!("diagram"))
  );
  assert!(chem.pointer("/options/1").is_none());

  let both = serde_json::to_value(definitions(&[NAMES[0], quantum::NAME, chemistry::NAME]))?;
  let both_chem = both.pointer("/2").cloned().unwrap_or_default();
  assert_eq!(
    both_chem.pointer("/options/1/name"),
    Some(&json!(chemistry::QUANTUM))
  );
  assert_eq!(
    both_chem.pointer("/options/1/options/0/required"),
    Some(&json!(false))
  );
  assert_eq!(
    both_chem.pointer("/options/1/options/1/required"),
    Some(&json!(false))
  );
  assert_eq!(
    both_chem.pointer("/options/1/options/3/name"),
    Some(&json!("trotter_steps"))
  );
  assert_eq!(
    both_chem.pointer("/options/1/options/3/max_value"),
    Some(&json!(4))
  );
  Ok(())
}

#[test]
fn adds_analysis_options_only_when_configured() -> Result<()> {
  let commands =
    serde_json::to_value(definitions(&[NAMES[0], NAMES[1], NAMES[2], analysis::NAME]))?;
  assert_eq!(commands.as_array().map(Vec::len), Some(4));
  let path = commands.pointer("/3").cloned().unwrap_or_default();
  assert_eq!(path.get("name"), Some(&json!(analysis::NAME)));
  assert_eq!(path.pointer("/options/0/name"), Some(&json!("start")));
  assert_eq!(path.pointer("/options/0/autocomplete"), Some(&json!(true)));
  assert_eq!(path.pointer("/options/1/name"), Some(&json!("end")));
  assert_eq!(path.pointer("/options/2/name"), Some(&json!("slices")));
  assert_eq!(path.pointer("/options/2/min_value"), Some(&json!(2)));
  assert_eq!(path.pointer("/options/2/max_value"), Some(&json!(14)));
  assert_eq!(path.pointer("/options/3/name"), Some(&json!("horizon")));
  assert_eq!(path.pointer("/options/4/name"), Some(&json!("omega")));
  assert_eq!(path.pointer("/options/5/name"), Some(&json!("animate")));
  assert_eq!(path.pointer("/options/6/name"), Some(&json!("diagram")));
  assert_eq!(path.pointer("/options/7/name"), Some(&json!("size")));
  Ok(())
}

#[test]
fn adds_gauge_subcommands_only_when_configured() -> Result<()> {
  let commands = serde_json::to_value(definitions(&[NAMES[0], gauge::NAME]))?;
  assert_eq!(commands.as_array().map(Vec::len), Some(2));
  let gauge = commands.pointer("/1").cloned().unwrap_or_default();
  assert_eq!(gauge.get("name"), Some(&json!(gauge::NAME)));
  assert_eq!(
    gauge.pointer("/options/0/name"),
    Some(&json!(gauge::MOSAIC))
  );
  assert_eq!(gauge.pointer("/options/0/type"), Some(&json!(1)));
  assert_eq!(
    gauge.pointer("/options/0/options/0/name"),
    Some(&json!("width"))
  );
  assert_eq!(
    gauge.pointer("/options/0/options/0/max_value"),
    Some(&json!(6))
  );
  assert_eq!(
    gauge.pointer("/options/0/options/2/name"),
    Some(&json!("beta"))
  );
  assert_eq!(
    gauge.pointer("/options/0/options/2/autocomplete"),
    Some(&json!(true))
  );
  assert_eq!(
    gauge.pointer("/options/1/name"),
    Some(&json!(gauge::CONFINE))
  );
  assert_eq!(
    gauge.pointer("/options/1/options/0/required"),
    Some(&json!(true))
  );
  assert_eq!(
    gauge.pointer("/options/1/options/2/choices/1/value"),
    Some(&json!(4))
  );
  assert_eq!(
    gauge.pointer("/options/1/options/4/max_value"),
    Some(&json!(8))
  );
  Ok(())
}

#[test]
fn registers_robot_quantum_subcommand_only_with_quantum() -> Result<()> {
  let solo = serde_json::to_value(definitions(&[NAMES[0], robotics::NAME]))?;
  let solo_robot = solo.pointer("/1").cloned().unwrap_or_default();
  assert_eq!(solo_robot.get("name"), Some(&json!(robotics::NAME)));
  assert_eq!(
    solo_robot.pointer("/options/0/name"),
    Some(&json!(robotics::CLASSICAL))
  );
  assert!(solo_robot.pointer("/options/1").is_none());

  let both = serde_json::to_value(definitions(&[NAMES[0], quantum::NAME, robotics::NAME]))?;
  let both_robot = both.pointer("/2").cloned().unwrap_or_default();
  assert_eq!(
    both_robot.pointer("/options/0/name"),
    Some(&json!(robotics::CLASSICAL))
  );
  assert_eq!(
    both_robot.pointer("/options/1/name"),
    Some(&json!(robotics::QUANTUM))
  );
  assert_eq!(
    both_robot.pointer("/options/1/options/0/required"),
    Some(&json!(false))
  );
  assert_eq!(
    both_robot.pointer("/options/1/options/1/name"),
    Some(&json!("pairs"))
  );
  assert_eq!(
    both_robot.pointer("/options/1/options/2/name"),
    Some(&json!("steps"))
  );
  Ok(())
}

#[tokio::test]
async fn registers_emote_commands_and_removes_retired_commands_while_preserving_launch()
-> Result<()> {
  use axum::{
    Json, Router,
    extract::Path,
    http::StatusCode,
    routing::{delete, get},
  };
  use tokio::sync::mpsc;
  let (deleted, mut removals) = mpsc::unbounded_channel();
  let command = |id: &str, name: &str, kind: u8| {
    json!({
        "id":id,"application_id":"42","type":kind,"name":name,"description":"Fixture","version":"1"
    })
  };
  let legacy = json!([
    command("11", "settings", 1),
    command("12", "launch", 4),
    command("13", "emote", 1),
    command("14", "emote-search", 1),
    command("15", "emote-compose", 1),
    command("16", "quantum-emote", 1)
  ]);
  let server = crate::tests::TestServer::start(
    Router::new()
      .route(
        "/api/v10/applications/42/commands",
        get(move || async move { Json(legacy) }).post(|Json(body): Json<Value>| async move {
          Json(json!({
              "id":"14","application_id":"42","type":1,
              "name":body.get("name"),"description":"Fixture","version":"1"
          }))
        }),
      )
      .route(
        "/api/v10/applications/42/commands/{id}",
        delete(move |Path(id): Path<String>| async move {
          drop(deleted.send(id));
          StatusCode::NO_CONTENT
        }),
      ),
  )
  .await?;
  register(
    &crate::tests::http_for(&server),
    &[NAMES[0], NAMES[1], NAMES[2], quantum::NAME],
  )
  .await?;
  for retired in ["11", "13", "14"] {
    assert_eq!(removals.try_recv()?.as_str(), retired);
  }
  assert_matches!(removals.try_recv(), Err(TryRecvError::Empty));
  register(&crate::tests::http_for(&server), &NAMES).await?;
  for retired in ["11", "13", "14", "16"] {
    assert_eq!(removals.try_recv()?.as_str(), retired);
  }
  assert_matches!(removals.try_recv(), Err(TryRecvError::Empty));
  Ok(())
}

#[tokio::test]
async fn stops_registration_when_discord_rejects_listing_creation_or_retirement() -> Result<()> {
  use axum::{Json, Router, http::StatusCode, routing::get};
  for stage in 0..3 {
    let server = crate::tests::TestServer::start(Router::new()
      .route("/api/v10/applications/42/commands", get(move || async move {
        if stage == 0 { (StatusCode::FORBIDDEN, Json(json!({"code":50013,"message":"denied"}))) }
        else { (StatusCode::OK, Json(json!([{"id":"11","application_id":"42","type":1,"name":"settings","description":"Fixture","version":"1"}]))) }
      }).post(move |Json(body): Json<Value>| async move {
        if stage == 1 { (StatusCode::FORBIDDEN, Json(json!({"code":50013,"message":"denied"}))) }
        else { (StatusCode::OK, Json(json!({"id":"14","application_id":"42","type":1,"name":body.get("name"),"description":"Fixture","version":"1"}))) }
      }))
      .route("/api/v10/applications/42/commands/11", axum::routing::delete(|| async { (StatusCode::FORBIDDEN, Json(json!({"code":50013,"message":"denied"}))) })))
      .await?;
    assert!(
      register(&crate::tests::http_for(&server), &NAMES)
        .await
        .is_err(),
      "stage {stage}"
    );
  }
  Ok(())
}
