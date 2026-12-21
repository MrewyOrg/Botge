//! Closed-form kinematics, spec parity, and rollout rejection cases.

#![expect(
  clippy::assertions_on_result_states,
  clippy::indexing_slicing,
  clippy::missing_panics_doc,
  clippy::unwrap_used,
  reason = "Fixture errors and assertion panics describe test failures"
)]

use base64::{Engine as _, engine::general_purpose::STANDARD};
use serde_json::Value;

use super::{fk_tcp, ik_tcp, jacobian_det_3d, pitch_inertia_det, verify_rollout};
use crate::{RoboticsError, SlotOutcome, plan_layout, types::ComposeRolloutResponse};

/// Lean-exported constants. Embedded so Miri never reads the filesystem.
const SPEC_JSON: &str = include_str!("../../../../robotics/proofs/spec.json");

fn ratio(spec: &Value, name: &str) -> f64 {
  let text = spec["constants"][name].as_str().unwrap();
  let (numerator, denominator) = text.split_once('/').unwrap();
  numerator.parse::<f64>().unwrap() / denominator.parse::<f64>().unwrap()
}

fn response_for(overlays: &[bool], mime: &str, media: &[u8]) -> ComposeRolloutResponse {
  let (num_columns, slots) = plan_layout(overlays).unwrap();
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
        settled: true,
      })
      .collect(),
    min_rim_clearance_m: 0.17,
    min_jacobian_det: 0.02,
    lyapunov_initial: 1.0,
    lyapunov_final: 0.1,
    sim_steps: 8,
    frame_count: 4,
    pick_order: slots.iter().map(|slot| slot.index).collect(),
    media_mime: mime.to_owned(),
    media_b64: STANDARD.encode(media),
    diagram_png_b64: None,
  }
}

#[test]
fn spec_constants_match_forward_kinematics_and_inertia() {
  let spec: Value = serde_json::from_str(SPEC_JSON).unwrap();
  assert_eq!(spec["constants"]["min_emotes"], 1);
  assert_eq!(spec["constants"]["max_emotes"], 4);
  assert_eq!(spec["constants"]["max_column_nudge"], "1/100");
  assert_eq!(spec["constants"]["max_park_kick"], "1/2");
  assert!((ratio(&spec, "max_column_nudge") - 0.01).abs() < 1e-12);
  assert!((ratio(&spec, "max_park_kick") - 0.5).abs() < 1e-12);
  let tcp = fk_tcp([0.0, 0.0, 0.0, 0.0, 0.0]);
  let reach = ratio(&spec, "l1") + ratio(&spec, "l2");
  let height = ratio(&spec, "z_base") - ratio(&spec, "d_grip");
  assert!((tcp[0] - reach).abs() < 1e-12);
  assert!(tcp[1].abs() < 1e-12);
  assert!((tcp[2] - height).abs() < 1e-12);
  let cosine = 1.0_f64;
  let beta = ratio(&spec, "beta");
  let expected = ratio(&spec, "gamma")
    .powi(2)
    .mul_add(-cosine, beta * (ratio(&spec, "alpha") - beta));
  assert!((pitch_inertia_det(0.0) - expected).abs() < 1e-12);
  assert!(pitch_inertia_det(core::f64::consts::PI) + 1.0e-12 >= 27.0 / 10_000.0);
}

#[test]
fn inverse_kinematics_round_trips_every_slot() {
  for length in 1..=4 {
    for mask in 0..(1u32 << length) {
      let overlays: Vec<bool> = (0..length).map(|bit| mask & (1 << bit) != 0).collect();
      let (_columns, slots) = plan_layout(&overlays).unwrap();
      for slot in slots {
        for point in [slot.bag_xyz, slot.stage_xyz] {
          let joints = ik_tcp(point).unwrap();
          let back = fk_tcp(joints);
          for axis in 0..3 {
            assert!(
              (back[axis] - point[axis]).abs() <= 1e-9,
              "{point:?} -> {back:?}"
            );
          }
          assert!(
            joints[1] + joints[2] + joints[3] == 0.0
              || (joints[1] + joints[2] + joints[3]).abs() < 1e-12
          );
          assert!((joints[0] + joints[4]).abs() < 1e-12);
          assert!(jacobian_det_3d(joints) < 0.0);
          assert!(jacobian_det_3d(joints).abs() > 0.014);
        }
      }
    }
  }
  assert_eq!(ik_tcp([0.0, 0.0, 0.07]), Err(RoboticsError::Invalid));
  assert_eq!(ik_tcp([0.01, 0.0, 0.14]), Err(RoboticsError::Invalid));
  assert_eq!(ik_tcp([2.0, 0.0, 0.07]), Err(RoboticsError::Invalid));
  assert!(super::check_reachable([0.001, 0.0, 0.34]).is_err());
}

#[test]
fn accepts_a_matching_rollout_and_rejects_each_break() {
  let webp = b"RIFF\0\0\0\0WEBP".as_slice();
  let png = b"\x89PNG\r\n\x1a\nok".as_slice();
  let overlays = [false, true];
  let (columns, slots) = plan_layout(&overlays).unwrap();
  let ok = response_for(&overlays, "image/webp", webp);
  assert!(verify_rollout(columns, &slots, &ok).is_ok());
  let png_ok = response_for(&overlays, "image/png", png);
  assert!(verify_rollout(columns, &slots, &png_ok).is_ok());

  let mut wrong_columns = ok.clone();
  wrong_columns.num_columns = 4;
  assert_eq!(
    verify_rollout(columns, &slots, &wrong_columns),
    Err(RoboticsError::Invalid)
  );
  let mut short = ok.clone();
  short.slots.pop();
  assert!(verify_rollout(columns, &slots, &short).is_err());
  let mut moved = ok.clone();
  moved.slots[0].bag_xyz[0] += 1e-6;
  assert!(verify_rollout(columns, &slots, &moved).is_err());
  for tweak in [
    |slot: &mut SlotOutcome| slot.index = slot.index.wrapping_add(1),
    |slot: &mut SlotOutcome| slot.column = slot.column.wrapping_add(1),
    |slot: &mut SlotOutcome| slot.layer = slot.layer.wrapping_add(1),
    |slot: &mut SlotOutcome| slot.overlay = !slot.overlay,
    |slot: &mut SlotOutcome| slot.stage_xyz[1] += 1e-6,
  ] {
    let mut drifted = ok.clone();
    tweak(&mut drifted.slots[0]);
    assert!(verify_rollout(columns, &slots, &drifted).is_err());
  }
  let mut on_axis = ok.clone();
  on_axis.slots[0].bag_xyz = [0.0, 0.0, 0.07];
  assert!(verify_rollout(columns, &slots, &on_axis).is_err());

  let mut clearance = ok.clone();
  clearance.min_rim_clearance_m = 0.0;
  assert!(verify_rollout(columns, &slots, &clearance).is_err());
  let mut jacobian = ok.clone();
  jacobian.min_jacobian_det = 0.01;
  assert!(verify_rollout(columns, &slots, &jacobian).is_err());
  let mut energy = ok.clone();
  energy.lyapunov_final = energy.lyapunov_initial;
  assert!(verify_rollout(columns, &slots, &energy).is_err());
  let mut negative = ok.clone();
  negative.lyapunov_final = -0.1;
  negative.lyapunov_initial = 0.0;
  assert!(verify_rollout(columns, &slots, &negative).is_err());

  let mut mime = ok.clone();
  mime.media_mime = "image/png".to_owned();
  assert!(verify_rollout(columns, &slots, &mime).is_err());
  let mut garbage = ok.clone();
  garbage.media_b64 = STANDARD.encode(b"hello");
  assert!(verify_rollout(columns, &slots, &garbage).is_err());

  let mut diagram = ok.clone();
  diagram.diagram_png_b64 = Some(STANDARD.encode(png));
  assert!(verify_rollout(columns, &slots, &diagram).is_ok());
  diagram.diagram_png_b64 = Some(STANDARD.encode(b"nope"));
  assert!(verify_rollout(columns, &slots, &diagram).is_err());

  let mut nan_clearance = ok.clone();
  nan_clearance.min_rim_clearance_m = f64::NAN;
  assert!(verify_rollout(columns, &slots, &nan_clearance).is_err());
  let mut nan_jacobian = ok.clone();
  nan_jacobian.min_jacobian_det = f64::NAN;
  assert!(verify_rollout(columns, &slots, &nan_jacobian).is_err());
  let mut bad_final = ok.clone();
  bad_final.slots[0].final_xyz[2] = f64::INFINITY;
  assert!(verify_rollout(columns, &slots, &bad_final).is_err());
  let mut bad_err = ok;
  bad_err.slots[0].settle_error_m = -0.01;
  assert!(verify_rollout(columns, &slots, &bad_err).is_err());
}
