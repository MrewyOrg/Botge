//! Closed-form verification against the certified chaotic planar three-body scenario constants.
//!
//! Unit tests verify every constant here matches the Lean-exported `orbital/proofs/spec.json`
//! so production and Docker builds do not embed files outside `crates/`.

use crate::{
  OrbitalError, RenderMode, Scenario,
  types::{OrbitalRolloutResponse, decode_diagram, decode_media},
};

/// Number of gravitating bodies in the planar three-body problem.
pub const NUM_BODIES: usize = 3;

/// Minimum tokens accepted by `/orbit-emote`.
pub const MIN_TOKENS: usize = 3;

/// Maximum tokens accepted by `/orbit-emote`.
pub const MAX_TOKENS: usize = 6;

/// Maximum absolute energy drift `|H(t) - H0|` allowed from the sidecar.
const ENERGY_DRIFT_MAX: f64 = 1.0 / 1000.0;

/// Maximum absolute angular momentum drift `|L(t) - L0|` allowed from the sidecar.
const ANG_MOM_DRIFT_MAX: f64 = 1.0 / 1_000_000_000.0;

/// Tolerance for matching initial invariants (`L0`, `H0`, `sundman_floor`).
const INVARIANT_TOL: f64 = 1e-10;

/// Verified floating-point scenario specification matching `orbital/proofs/spec.json`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ScenarioSpec {
  /// Scenario identifier.
  pub scenario: Scenario,
  /// Body masses `(m0, m1, m2)`.
  pub masses: [f64; 3],
  /// Initial positions `(q0, q1, q2)`.
  pub positions: [[f64; 2]; 3],
  /// Initial momenta `(p0, p1, p2)`.
  pub momenta: [[f64; 2]; 3],
  /// Exact initial angular momentum `L0`.
  pub ang_mom: f64,
  /// Exact initial kinetic energy `T0`.
  pub kinetic: f64,
  /// Exact initial polar moment of inertia `I0`.
  pub inertia: f64,
  /// Exact initial derivative `I'(0)`.
  pub inertia_dot: f64,
  /// Exact initial Hamiltonian energy `H0` when rational (Pythagorean scenario).
  pub exact_energy: Option<f64>,
  /// Certified Sundman inertia floor `L0^4 / (4 K^2)`.
  pub sundman_floor: f64,
}

const CLASSIC_SPEC: ScenarioSpec = ScenarioSpec {
  scenario: Scenario::Classic,
  masses: [1.0, 1.0, 1.0],
  positions: [[-1.0, 0.0], [3.0 / 5.0, -4.0 / 5.0], [2.0 / 5.0, 4.0 / 5.0]],
  momenta: [
    [1.0 / 4.0, -1.0 / 4.0],
    [-1.0 / 2.0, 1.0 / 5.0],
    [1.0 / 4.0, 1.0 / 20.0],
  ],
  ang_mom: -21.0 / 100.0,
  kinetic: 6.0 / 25.0,
  inertia: 14.0 / 5.0,
  inertia_dot: -57.0 / 50.0,
  exact_energy: None,
  sundman_floor: 21_609.0 / 16_000_000_000_000.0,
};

const PYTHAGOREAN_SPEC: ScenarioSpec = ScenarioSpec {
  scenario: Scenario::Pythagorean,
  masses: [3.0, 4.0, 5.0],
  positions: [[1.0, 3.0], [-2.0, -1.0], [1.0, -1.0]],
  momenta: [[0.0, 0.0], [0.0, 0.0], [0.0, 0.0]],
  ang_mom: 0.0,
  kinetic: 0.0,
  inertia: 60.0,
  inertia_dot: 0.0,
  exact_energy: Some(-769.0 / 60.0),
  sundman_floor: 0.0,
};

const UNSTABLE_LAGRANGE_SPEC: ScenarioSpec = ScenarioSpec {
  scenario: Scenario::UnstableLagrange,
  masses: [1.0, 1.0, 1.0],
  positions: [
    [1.0, 0.0],
    [-1.0 / 2.0, 97.0 / 112.0],
    [-1.0 / 2.0, -97.0 / 112.0],
  ],
  momenta: [
    [1.0 / 25.0, 19.0 / 25.0],
    [-1899.0 / 2800.0, -19.0 / 50.0],
    [1787.0 / 2800.0, -19.0 / 50.0],
  ],
  ang_mom: 357_523.0 / 156_800.0,
  kinetic: 1_360_469.0 / 1_568_000.0,
  inertia: 18_817.0 / 6_272.0,
  inertia_dot: 3.0 / 25.0,
  exact_energy: None,
  sundman_floor: 16_338_641_492_299_436.0 / 870_455_804_166_144e6,
};

/// Returns the certified scenario specification matching `orbital/proofs/spec.json`.
#[must_use]
pub const fn certified_spec(scenario: Scenario) -> ScenarioSpec {
  match scenario {
    Scenario::Classic => CLASSIC_SPEC,
    Scenario::Pythagorean => PYTHAGOREAN_SPEC,
    Scenario::UnstableLagrange => UNSTABLE_LAGRANGE_SPEC,
  }
}

/// Checks closed-form initial invariants of a [`ScenarioSpec`].
///
/// # Errors
///
/// Returns [`OrbitalError::Invalid`] if masses are non-positive, center-of-mass or momentum is
/// non-zero, or Sundman's inequality fails.
pub(crate) fn verify_spec_invariants(spec: &ScenarioSpec) -> Result<(), OrbitalError> {
  if spec.masses.iter().any(|m| *m <= 0.0 || !m.is_finite()) {
    return Err(OrbitalError::Invalid);
  }
  let com_x: f64 = spec
    .masses
    .iter()
    .zip(&spec.positions)
    .map(|(m, q)| m * q[0])
    .sum();
  let com_y: f64 = spec
    .masses
    .iter()
    .zip(&spec.positions)
    .map(|(m, q)| m * q[1])
    .sum();
  let px: f64 = spec.momenta.iter().map(|p| p[0]).sum();
  let py: f64 = spec.momenta.iter().map(|p| p[1]).sum();
  if com_x.abs() > INVARIANT_TOL
    || com_y.abs() > INVARIANT_TOL
    || px.abs() > INVARIANT_TOL
    || py.abs() > INVARIANT_TOL
  {
    return Err(OrbitalError::Invalid);
  }
  let lhs = spec
    .ang_mom
    .mul_add(spec.ang_mom, spec.inertia_dot * spec.inertia_dot / 4.0);
  let rhs = 2.0 * spec.inertia * spec.kinetic;
  if lhs > rhs + INVARIANT_TOL {
    return Err(OrbitalError::Invalid);
  }
  Ok(())
}

/// Checks a sidecar response against the certified scenario spec.
///
/// # Errors
///
/// Returns [`OrbitalError::Invalid`] when scenario, energy/momentum drift, Sundman floor,
/// separation, FTLE, step count, or media bytes fail verification.
pub fn verify_rollout(
  expected: Scenario,
  response: &OrbitalRolloutResponse,
) -> Result<(), OrbitalError> {
  verify_and_decode_media(expected, None, response).map(|_| ())
}

/// Checks a sidecar response, enforces `expected_mode` when provided, and returns decoded media.
///
/// # Errors
///
/// Returns [`OrbitalError::Invalid`] on any invariant, MIME, or signature mismatch.
pub(crate) fn verify_and_decode_media(
  expected: Scenario,
  expected_mode: Option<RenderMode>,
  response: &OrbitalRolloutResponse,
) -> Result<Vec<u8>, OrbitalError> {
  if response.scenario != expected {
    return Err(OrbitalError::Invalid);
  }
  let spec = certified_spec(expected);
  verify_spec_invariants(&spec)?;
  let exact_energy_ok = spec
    .exact_energy
    .is_none_or(|e0| (response.initial_energy - e0).abs() <= INVARIANT_TOL);
  let scalars_ok = response.initial_energy.is_finite()
    && response.initial_ang_mom.is_finite()
    && exact_energy_ok
    && (response.initial_ang_mom - spec.ang_mom).abs() <= INVARIANT_TOL
    && (response.sundman_floor - spec.sundman_floor).abs() <= INVARIANT_TOL
    && response.max_energy_drift.is_finite()
    && response.max_energy_drift >= 0.0
    && response.max_energy_drift <= ENERGY_DRIFT_MAX
    && response.max_ang_mom_drift.is_finite()
    && response.max_ang_mom_drift >= 0.0
    && response.max_ang_mom_drift <= ANG_MOM_DRIFT_MAX
    && response.min_inertia.is_finite()
    && response.min_inertia + INVARIANT_TOL >= spec.sundman_floor
    && response.min_separation.is_finite()
    && response.min_separation > 0.0
    && response.final_ftle.is_finite()
    && response.sim_steps > 0
    && response.frame_count > 0;
  if !scalars_ok {
    return Err(OrbitalError::Invalid);
  }
  let media = decode_media(&response.media_b64)?;
  let webp = media.starts_with(b"RIFF") && media.get(8..12) == Some(b"WEBP".as_slice());
  let actual_mime = if webp { "image/webp" } else { "image/png" };
  if response.media_mime != actual_mime {
    return Err(OrbitalError::Invalid);
  }
  if let Some(mode) = expected_mode {
    let expected_mime = if mode.animate() {
      "image/webp"
    } else {
      "image/png"
    };
    if actual_mime != expected_mime {
      return Err(OrbitalError::Invalid);
    }
  }
  if let Some(diagram) = response.diagram_png_b64.as_deref() {
    decode_diagram(diagram)?;
  }
  Ok(media)
}

#[cfg(test)]
mod tests;
