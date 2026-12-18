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
    "Built 3D `/emote-compose` (2 cols, 1 overlay) · clear 0.17 m · settled"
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
    "Built 3D `/emote-compose` (1 col, 0 overlays) · clear 0.17 m · unsettled"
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
