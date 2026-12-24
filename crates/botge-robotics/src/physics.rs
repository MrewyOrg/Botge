//! Closed-form 5-DOF kinematics and rollout checks against the certified spec.

use crate::{
  PlannedSlot, RenderMode, RoboticsError,
  types::{ComposeRolloutResponse, decode_diagram, decode_media},
};

const Z_BASE: f64 = 1.0 / 5.0;
const L1: f64 = 9.0 / 20.0;
const L2: f64 = 2.0 / 5.0;
const D_GRIP: f64 = 3.0 / 50.0;
const RHO_MIN_SQ: f64 = (1.0 / 5.0) * (1.0 / 5.0);
const RHO_MAX_SQ: f64 = (4.0 / 5.0) * (4.0 / 5.0);
const ALPHA: f64 = 83.0 / 400.0;
const BETA: f64 = 4.0 / 125.0;
const GAMMA: f64 = 27.0 / 500.0;

const CLEAR_Z: f64 = 9.0 / 25.0;
const PLACE_Z: f64 = 7.0 / 100.0;
const PLACE_LIFT_M: f64 = 0.004;
const PARK_Q: Joints = [
  2.0 * core::f64::consts::PI / 3.0,
  1.15,
  -1.35,
  0.20,
  -2.0 * core::f64::consts::PI / 3.0,
];

/// Absolute tolerance for sidecar coordinates that repeat the closed-form slot map.
const COORD_TOLERANCE: f64 = 1.0 / 1_000_000_000.0;

/// Joint vector `(q0, q1, q2, q3, q4)`.
pub(crate) type Joints = [f64; 5];

/// Tool-center point of the elbow-up cylindrical arm.
#[must_use]
pub fn fk_tcp(joints: Joints) -> [f64; 3] {
  let reach = (L2 * (joints[1] + joints[2]).cos()).mul_add(1.0, L1 * joints[1].cos());
  let height = (L2 * (joints[1] + joints[2]).sin()).mul_add(1.0, L1 * joints[1].sin());
  [
    reach * joints[0].cos(),
    reach * joints[0].sin(),
    Z_BASE + height - D_GRIP,
  ]
}

/// Elbow-up inverse kinematics with an upright, world-aligned wrist.
///
/// # Errors
///
/// Returns [`RoboticsError::Invalid`] when the target is on the yaw axis or outside the certified
/// annulus.
pub fn ik_tcp(point: [f64; 3]) -> Result<Joints, RoboticsError> {
  let [x_coord, y_coord, z_coord] = point;
  let radius = x_coord.hypot(y_coord);
  let height = z_coord + D_GRIP - Z_BASE;
  let rho2 = height.mul_add(height, radius * radius);
  if radius <= 0.0 || rho2 < RHO_MIN_SQ || rho2 > RHO_MAX_SQ {
    return Err(RoboticsError::Invalid);
  }
  let cosine = (L2.mul_add(-L2, L1.mul_add(-L1, rho2))) / (2.0 * L1 * L2);
  let sine = -(cosine.mul_add(-cosine, 1.0)).sqrt();
  let q0 = y_coord.atan2(x_coord);
  let q2 = sine.atan2(cosine);
  let q1 = height.atan2(radius) - (L2 * sine).atan2(L2.mul_add(cosine, L1));
  Ok([q0, q1, q2, -(q1 + q2), -q0])
}

/// Determinant of the `(q0, q1, q2)` Jacobian. Negative on the elbow-up branch.
#[must_use]
pub fn jacobian_det_3d(joints: Joints) -> f64 {
  let reach = (L2 * (joints[1] + joints[2]).cos()).mul_add(1.0, L1 * joints[1].cos());
  reach * L1 * L2 * joints[2].sin()
}

/// Pitch-inertia determinant `β(α-β) - γ² cos² q2`.
#[must_use]
pub fn pitch_inertia_det(q2: f64) -> f64 {
  (GAMMA * GAMMA * q2.cos()).mul_add(-q2.cos(), BETA * (ALPHA - BETA))
}

/// Exact L2 joint-space travel cost across all pick-and-place waypoints from park back to park.
///
/// # Errors
///
/// Returns [`RoboticsError::Invalid`] when `pick_order` references a missing slot or a waypoint
/// lies outside the certified reachable annulus.
pub fn schedule_joint_cost(slots: &[PlannedSlot], pick_order: &[u8]) -> Result<f64, RoboticsError> {
  let mut q_current = PARK_Q;
  let mut total = 0.0;
  for &idx in pick_order {
    let slot = slots
      .iter()
      .find(|s| s.index == idx)
      .ok_or(RoboticsError::Invalid)?;
    let [bx, by, _bz] = slot.bag_xyz;
    let [sx, sy, _sz] = slot.stage_xyz;
    for target in [
      ik_tcp([bx, by, CLEAR_Z])?,
      ik_tcp(slot.bag_xyz)?,
      ik_tcp([bx, by, CLEAR_Z])?,
      ik_tcp([sx, sy, CLEAR_Z])?,
      ik_tcp([sx, sy, PLACE_Z + PLACE_LIFT_M])?,
      ik_tcp([sx, sy, CLEAR_Z])?,
    ] {
      total += joint_dist(q_current, target);
      q_current = target;
    }
  }
  total += joint_dist(q_current, PARK_Q);
  Ok(total)
}

fn joint_dist(a: Joints, b: Joints) -> f64 {
  a.iter()
    .zip(b)
    .map(|(x, y)| {
      let d = x - y;
      d * d
    })
    .sum::<f64>()
    .sqrt()
}

/// Checks a sidecar response against the planned slots and the closed-form arm.
///
/// # Errors
///
/// Returns [`RoboticsError::Invalid`] when columns, slots, coordinates, reachability, clearance,
/// Jacobian, Lyapunov values, or media bytes disagree with the certificate.
pub fn verify_rollout(
  num_columns: u8,
  slots: &[PlannedSlot],
  response: &ComposeRolloutResponse,
) -> Result<(), RoboticsError> {
  verify_and_decode_media(num_columns, slots, None, None, response).map(|_| ())
}

/// Checks a sidecar response, enforces `expected_mode` and `expected_pick_order` when given, and
/// returns decoded media.
///
/// # Errors
///
/// Returns [`RoboticsError::Invalid`] when columns, slots, pick order, coordinates, reachability,
/// clearance, Jacobian, Lyapunov values, MIME type, or media bytes disagree with the certificate.
pub(crate) fn verify_and_decode_media(
  num_columns: u8,
  slots: &[PlannedSlot],
  expected_mode: Option<RenderMode>,
  expected_pick_order: Option<&[u8]>,
  response: &ComposeRolloutResponse,
) -> Result<Vec<u8>, RoboticsError> {
  if response.num_columns != num_columns || response.slots.len() != slots.len() {
    return Err(RoboticsError::Invalid);
  }
  let default_order: Vec<u8> = slots.iter().map(|slot| slot.index).collect();
  let wanted_order = expected_pick_order.unwrap_or(&default_order);
  if response.pick_order != wanted_order {
    return Err(RoboticsError::Invalid);
  }
  for (planned, actual) in slots.iter().zip(&response.slots) {
    if !slot_matches(planned, actual) {
      return Err(RoboticsError::Invalid);
    }
    check_reachable(planned.bag_xyz)?;
    check_reachable(planned.stage_xyz)?;
  }
  let scalars_ok = response.min_rim_clearance_m > 0.0
    && response.min_jacobian_det > 0.01
    && response.lyapunov_initial > response.lyapunov_final
    && response.lyapunov_final >= 0.0;
  if !scalars_ok {
    return Err(RoboticsError::Invalid);
  }
  let media = decode_media(&response.media_b64)?;
  let webp = media.starts_with(b"RIFF") && media.get(8..12) == Some(b"WEBP".as_slice());
  let actual_mime = if webp { "image/webp" } else { "image/png" };
  if response.media_mime != actual_mime {
    return Err(RoboticsError::Invalid);
  }
  if let Some(mode) = expected_mode {
    let expected_mime = if mode.animate() {
      "image/webp"
    } else {
      "image/png"
    };
    if actual_mime != expected_mime {
      return Err(RoboticsError::Invalid);
    }
  }
  if let Some(diagram) = response.diagram_png_b64.as_deref() {
    decode_diagram(diagram)?;
  }
  Ok(media)
}

fn slot_matches(planned: &PlannedSlot, actual: &crate::SlotOutcome) -> bool {
  actual.index == planned.index
    && actual.column == planned.column
    && actual.layer == planned.layer
    && actual.overlay == planned.overlay
    && near(actual.bag_xyz, planned.bag_xyz)
    && near(actual.stage_xyz, planned.stage_xyz)
    && actual.final_xyz.iter().all(|value| value.is_finite())
    && actual.settle_error_m.is_finite()
    && actual.settle_error_m >= 0.0
}

/// # Errors
///
/// Returns [`RoboticsError::Invalid`] when the point is outside the annulus or the forward map
/// misses it.
fn check_reachable(point: [f64; 3]) -> Result<(), RoboticsError> {
  let joints = ik_tcp(point)?;
  if near(fk_tcp(joints), point) && jacobian_det_3d(joints).abs() > 0.014 {
    Ok(())
  } else {
    Err(RoboticsError::Invalid)
  }
}

fn near(actual: [f64; 3], expected: [f64; 3]) -> bool {
  actual
    .iter()
    .zip(expected)
    .all(|(left, right)| (left - right).abs() <= COORD_TOLERANCE)
}

#[cfg(test)]
mod tests;
