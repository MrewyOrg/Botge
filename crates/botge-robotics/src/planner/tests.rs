//! Caption, thumbnail encoding, and diagram presence checks.

#![expect(
  clippy::assertions_on_result_states,
  clippy::missing_errors_doc,
  clippy::indexing_slicing,
  clippy::missing_panics_doc,
  clippy::unwrap_used,
  reason = "Fixture errors and assertion panics describe test failures"
)]

use base64::{Engine as _, engine::general_purpose::STANDARD};
use botge_domain::emotes::{Emote, Source};

use super::{RolloutConfig, RolloutPlan};
use crate::{
  Diagram, RenderMode, RoboticsError, Size,
  types::{ComposeRolloutResponse, SlotOutcome},
};

fn emote(name: &str, overlaying: bool) -> Emote {
  Emote {
    id: name.to_owned(),
    name: name.to_owned(),
    source: Source::SevenTv,
    image: "https://cdn.7tv.app/emote/x/2x.webp".to_owned(),
    sizes: [(2, "https://cdn.7tv.app/emote/x/2x.webp".to_owned())].into(),
    animated: false,
    overlaying,
    tags: Vec::new(),
    added: false,
  }
}

#[test]
fn captions_a_settled_two_column_rollout() -> anyhow::Result<()> {
  let config = RolloutConfig {
    size: Size::try_from(3)?,
    mode: RenderMode::Animate,
    diagram: Diagram::Omit,
  };
  let plan = RolloutPlan::new(
    vec![
      emote("wave", false),
      emote("hat", true),
      emote("star", false),
    ],
    config,
  )?;
  let thumbs = vec![None, Some(b"\x89PNG\r\n\x1a\n".to_vec()), None];
  let request = plan.request(&thumbs)?;
  assert!(request.animate);
  assert!(!request.include_diagram);
  assert_eq!(request.size, 3);
  assert_eq!(
    request.items[1].sprite_png_b64.as_deref(),
    Some(STANDARD.encode(b"\x89PNG\r\n\x1a\n").as_str())
  );
  let verified = plan.resolve(response_from_emotes(&[false, true, false], true, None))?;
  assert_eq!(
    verified.to_string(),
    "The arm placed `/emote-compose` (2 cols, 1 overlay) · clear 0.17 m · settled..."
  );
  assert_eq!(verified.size().get(), 3);
  assert_eq!(verified.emotes().len(), 3);
  assert_eq!(verified.media_mime(), "image/webp");
  assert!(verified.media().starts_with(b"RIFF"));
  assert!(verified.diagram_png().is_none());
  Ok(())
}

fn response_from_emotes(
  overlays: &[bool],
  settled: bool,
  diagram: Option<String>,
) -> ComposeRolloutResponse {
  let (num_columns, slots) = crate::plan_layout(overlays).unwrap();
  ComposeRolloutResponse {
    num_columns,
    slots: slots
      .iter()
      .map(|slot| SlotOutcome {
        index: slot.index,
        column: slot.column,
        layer: slot.layer,
        overlay: slot.overlay,
        bag_xyz: slot.bag_xyz,
        stage_xyz: slot.stage_xyz,
        final_xyz: slot.stage_xyz,
        settle_error_m: 0.0,
        settled,
      })
      .collect(),
    min_rim_clearance_m: 0.17,
    min_jacobian_det: 0.02,
    lyapunov_initial: 1.0,
    lyapunov_final: 0.2,
    sim_steps: 4,
    frame_count: 2,
    pick_order: slots.iter().map(|slot| slot.index).collect(),
    media_mime: "image/webp".to_owned(),
    media_b64: STANDARD.encode(b"RIFF\0\0\0\0WEBP"),
    diagram_png_b64: diagram,
  }
}

#[test]
fn rejects_bad_counts_and_diagram_mismatches() {
  assert_eq!(
    RolloutPlan::new(vec![], RolloutConfig::default()).unwrap_err(),
    RoboticsError::Invalid
  );
  assert_eq!(
    RolloutPlan::new(vec![emote("", false)], RolloutConfig::default()).unwrap_err(),
    RoboticsError::Invalid
  );
  assert_eq!(
    RolloutPlan::new(
      vec![emote(&"a".repeat(101), false)],
      RolloutConfig::default()
    )
    .unwrap_err(),
    RoboticsError::Invalid
  );
  let plan = RolloutPlan::new(vec![emote("wave", false)], RolloutConfig::default()).unwrap();
  assert_eq!(plan.request(&[]).unwrap_err(), RoboticsError::Invalid);
  let moving = plan
    .resolve(response_from_emotes(&[false], false, None))
    .unwrap();
  assert_eq!(
    moving.to_string(),
    "The arm placed `/emote-compose` (1 col, 0 overlays) · clear 0.17 m · unsettled..."
  );

  let with_diagram = RolloutPlan::new(
    vec![emote("wave", false)],
    RolloutConfig {
      diagram: Diagram::Include,
      ..RolloutConfig::default()
    },
  )
  .unwrap();
  let png = STANDARD.encode(b"\x89PNG\r\n\x1a\ndiagram");
  let verified = with_diagram
    .clone()
    .resolve(response_from_emotes(&[false], true, Some(png)))
    .unwrap();
  assert!(verified.diagram_png().unwrap().starts_with(b"\x89PNG"));
  assert!(
    with_diagram
      .resolve(response_from_emotes(&[false], true, None))
      .is_err()
  );
  let omitted = RolloutPlan::new(vec![emote("wave", false)], RolloutConfig::default()).unwrap();
  assert!(
    omitted
      .resolve(response_from_emotes(
        &[false],
        true,
        Some(STANDARD.encode(b"\x89PNG\r\n\x1a\nx"))
      ))
      .is_err()
  );

  let strip_plan = RolloutPlan::new(
    vec![emote("wave", false)],
    RolloutConfig {
      mode: RenderMode::Strip,
      ..RolloutConfig::default()
    },
  )
  .unwrap();
  let mut png_response = response_from_emotes(&[false], true, None);
  png_response.media_mime = "image/png".to_owned();
  png_response.media_b64 = STANDARD.encode(b"\x89PNG\r\n\x1a\nstrip");
  assert_eq!(
    strip_plan
      .clone()
      .resolve(png_response.clone())
      .unwrap()
      .media_mime(),
    "image/png"
  );
  assert_eq!(
    strip_plan
      .resolve(response_from_emotes(&[false], true, None))
      .unwrap_err(),
    RoboticsError::Invalid
  );
  let animate_plan =
    RolloutPlan::new(vec![emote("wave", false)], RolloutConfig::default()).unwrap();
  assert_eq!(
    animate_plan.resolve(png_response).unwrap_err(),
    RoboticsError::Invalid
  );
}

#[test]
#[expect(
  clippy::too_many_lines,
  reason = "Covers invalid names, kicks, nudges, orders, and cost/no-cost captions together"
)]
fn quantum_rollout_plan_validates_order_nudges_and_kick() {
  use crate::{
    QuantumRolloutParams, QuantumTelemetryRequest, legal_pick_orders, plan_layout_with_nudges,
    schedule_joint_cost,
  };

  let overlays = [false, true, false, true];
  let orders = legal_pick_orders(&overlays).unwrap();
  assert_eq!(orders.len(), 6);
  assert_eq!(orders[0], vec![0, 1, 2, 3]);
  assert!(orders.contains(&vec![2, 0, 3, 1]));

  let (_cols, nudged) = plan_layout_with_nudges(&overlays, Some(&[-0.008, 0.008])).unwrap();
  let cost_alt = schedule_joint_cost(&nudged, &[2, 0, 3, 1]).unwrap();
  assert!(cost_alt > 0.0);
  assert!(plan_layout_with_nudges(&overlays, Some(&[0.02, 0.0])).is_err());
  assert!(plan_layout_with_nudges(&overlays, Some(&[0.0])).is_err());
  assert!(schedule_joint_cost(&nudged, &[9]).is_err());

  let emotes = vec![
    emote("b1", false),
    emote("o1", true),
    emote("b2", false),
    emote("o2", true),
  ];
  let bad_kick = QuantumRolloutParams {
    pick_order: vec![2, 0, 3, 1],
    column_nudges_m: vec![-0.008, 0.008],
    park_kick_rad_s: [0.9, 0.0],
    telemetry: QuantumTelemetryRequest {
      circuit: "GHZ-4".to_owned(),
      steps: 3,
      pick_order: vec![2, 0, 3, 1],
      qaoa_cost: Some(cost_alt),
      uniform_mean_cost: Some(cost_alt + 0.2),
      column_nudges_mm: vec![-8.0, 8.0],
      park_kick_rad_s: [0.9, 0.0],
    },
  };
  assert!(RolloutPlan::new_quantum(emotes.clone(), RolloutConfig::default(), bad_kick).is_err());

  let mut empty_name = emotes.clone();
  empty_name[0].name.clear();
  let valid_params = QuantumRolloutParams {
    pick_order: vec![2, 0, 3, 1],
    column_nudges_m: vec![-0.008, 0.008],
    park_kick_rad_s: [0.2, -0.1],
    telemetry: QuantumTelemetryRequest {
      circuit: "GHZ-4".to_owned(),
      steps: 3,
      pick_order: vec![2, 0, 3, 1],
      qaoa_cost: None,
      uniform_mean_cost: None,
      column_nudges_mm: vec![-8.0, 8.0],
      park_kick_rad_s: [0.2, -0.1],
    },
  };
  assert!(
    RolloutPlan::new_quantum(empty_name, RolloutConfig::default(), valid_params.clone()).is_err()
  );
  let mut nan_kick = valid_params.clone();
  nan_kick.park_kick_rad_s = [f64::NAN, 0.0];
  assert!(RolloutPlan::new_quantum(emotes.clone(), RolloutConfig::default(), nan_kick).is_err());
  let mut bad_nudge = valid_params.clone();
  bad_nudge.column_nudges_m = vec![0.05, 0.0];
  assert!(RolloutPlan::new_quantum(emotes.clone(), RolloutConfig::default(), bad_nudge).is_err());
  let no_cost_plan =
    RolloutPlan::new_quantum(emotes.clone(), RolloutConfig::default(), valid_params).unwrap();

  let mut bad_order = QuantumRolloutParams {
    pick_order: vec![1, 0, 2, 3],
    column_nudges_m: vec![-0.008, 0.008],
    park_kick_rad_s: [0.2, -0.1],
    telemetry: QuantumTelemetryRequest {
      circuit: "GHZ-4".to_owned(),
      steps: 3,
      pick_order: vec![1, 0, 2, 3],
      qaoa_cost: None,
      uniform_mean_cost: None,
      column_nudges_mm: vec![-8.0, 8.0],
      park_kick_rad_s: [0.2, -0.1],
    },
  };
  assert!(
    RolloutPlan::new_quantum(emotes.clone(), RolloutConfig::default(), bad_order.clone()).is_err()
  );
  bad_order.pick_order = vec![2, 0, 3, 1];
  bad_order.telemetry.pick_order = vec![2, 0, 3, 1];
  bad_order.telemetry.qaoa_cost = Some(40.2);
  bad_order.telemetry.uniform_mean_cost = Some(40.6);

  let plan = RolloutPlan::new_quantum(emotes, RolloutConfig::default(), bad_order).unwrap();
  let req = plan.request(&[None, None, None, None]).unwrap();
  assert_eq!(req.pick_order.as_deref(), Some(&[2, 0, 3, 1][..]));
  assert!(req.quantum_telemetry.is_some());

  let (num_columns, slots) = plan_layout_with_nudges(&overlays, Some(&[-0.008, 0.008])).unwrap();
  let resp = ComposeRolloutResponse {
    num_columns,
    slots: slots
      .iter()
      .map(|slot| SlotOutcome {
        index: slot.index,
        column: slot.column,
        layer: slot.layer,
        overlay: slot.overlay,
        bag_xyz: slot.bag_xyz,
        stage_xyz: slot.stage_xyz,
        final_xyz: slot.stage_xyz,
        settle_error_m: 0.0,
        settled: true,
      })
      .collect(),
    min_rim_clearance_m: 0.17,
    min_jacobian_det: 0.02,
    lyapunov_initial: 1.0,
    lyapunov_final: 0.2,
    sim_steps: 4,
    frame_count: 2,
    pick_order: vec![2, 0, 3, 1],
    media_mime: "image/webp".to_owned(),
    media_b64: STANDARD.encode(b"RIFF\0\0\0\0WEBP"),
    diagram_png_b64: None,
  };
  let verified = plan.clone().resolve(resp.clone()).unwrap();
  assert!(verified.to_string().contains("GHZ-4"));
  assert!(verified.to_string().contains("order 2→0→3→1"));
  assert!(verified.to_string().contains("QAOA 40.20 vs 40.60 rad"));
  let no_cost_verified = no_cost_plan.resolve(resp.clone()).unwrap();
  assert!(!no_cost_verified.to_string().contains("QAOA "));
  let mut wrong_order = resp;
  wrong_order.pick_order = vec![0, 1, 2, 3];
  assert_eq!(
    plan.resolve(wrong_order).unwrap_err(),
    RoboticsError::Invalid
  );
}
