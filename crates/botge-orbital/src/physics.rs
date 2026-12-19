//! Closed-form verification against the Lean-exported `orbital/proofs/spec.json`.

use serde::Deserialize;

use crate::{
  OrbitalError, RenderMode, Scenario,
  types::{OrbitalRolloutResponse, decode_diagram, decode_media},
};

/// Embedded Lean-exported specification (Miri-safe: zero host file I/O).
const SPEC_JSON: &str = include_str!("../../../orbital/proofs/spec.json");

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

/// Raw JSON shape of `orbital/proofs/spec.json`.
#[derive(Debug, Deserialize)]
struct RawSpec {
  scenarios: Vec<RawScenario>,
}

#[derive(Debug, Deserialize)]
struct RawScenario {
  name: String,
  masses: [String; 3],
  positions: [[String; 2]; 3],
  momenta: [[String; 2]; 3],
  ang_mom: String,
  kinetic: String,
  inertia: String,
  inertia_dot: String,
  exact_energy: Option<String>,
  sundman_floor_num: u128,
  sundman_floor_den: u128,
}

/// Verified floating-point scenario specification parsed from `spec.json`.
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

/// # Errors
///
/// Returns [`OrbitalError::Invalid`] if parsing fails, the denominator is zero, or any value is
/// non-finite.
fn parse_rat(text: &str) -> Result<f64, OrbitalError> {
  if let Some((num_s, den_s)) = text.split_once('/') {
    let num: f64 = num_s.parse().map_err(|_err| OrbitalError::Invalid)?;
    let den: f64 = den_s.parse().map_err(|_err| OrbitalError::Invalid)?;
    if den == 0.0 || !num.is_finite() || !den.is_finite() {
      return Err(OrbitalError::Invalid);
    }
    Ok(num / den)
  } else {
    let value: f64 = text.parse().map_err(|_err| OrbitalError::Invalid)?;
    if !value.is_finite() {
      return Err(OrbitalError::Invalid);
    }
    Ok(value)
  }
}

/// # Errors
///
/// Returns [`OrbitalError::Invalid`] if either coordinate cannot be parsed as a finite rational.
fn parse_pair(pair: &[String; 2]) -> Result<[f64; 2], OrbitalError> {
  Ok([parse_rat(&pair[0])?, parse_rat(&pair[1])?])
}

/// Loads the certified specification for `scenario` from the embedded `spec.json`.
///
/// # Errors
///
/// Returns [`OrbitalError::Invalid`] if the embedded specification cannot be parsed or lacks
/// `scenario`.
pub fn certified_spec(scenario: Scenario) -> Result<ScenarioSpec, OrbitalError> {
  let raw: RawSpec = serde_json::from_str(SPEC_JSON).map_err(|_err| OrbitalError::Invalid)?;
  let entry = raw
    .scenarios
    .into_iter()
    .find(|item| item.name == scenario.as_str())
    .ok_or(OrbitalError::Invalid)?;
  let floor = u128_to_f64(entry.sundman_floor_num) / u128_to_f64(entry.sundman_floor_den);
  let exact_energy = entry.exact_energy.as_deref().map(parse_rat).transpose()?;
  Ok(ScenarioSpec {
    scenario,
    masses: [
      parse_rat(&entry.masses[0])?,
      parse_rat(&entry.masses[1])?,
      parse_rat(&entry.masses[2])?,
    ],
    positions: [
      parse_pair(&entry.positions[0])?,
      parse_pair(&entry.positions[1])?,
      parse_pair(&entry.positions[2])?,
    ],
    momenta: [
      parse_pair(&entry.momenta[0])?,
      parse_pair(&entry.momenta[1])?,
      parse_pair(&entry.momenta[2])?,
    ],
    ang_mom: parse_rat(&entry.ang_mom)?,
    kinetic: parse_rat(&entry.kinetic)?,
    inertia: parse_rat(&entry.inertia)?,
    inertia_dot: parse_rat(&entry.inertia_dot)?,
    exact_energy,
    sundman_floor: floor,
  })
}

/// Converts a `u128` certificate numerator or denominator to `f64` without casts.
fn u128_to_f64(value: u128) -> f64 {
  let hi_bits = u64::try_from(value >> 64).unwrap_or(u64::MAX);
  let lo_bits = u64::try_from(value & u128::from(u64::MAX)).unwrap_or(u64::MAX);
  let hi = f64::from(u32::try_from(hi_bits & u64::from(u32::MAX)).unwrap_or(u32::MAX)).mul_add(
    2f64.powi(64),
    f64::from(u32::try_from(hi_bits >> 32).unwrap_or(u32::MAX)) * 2f64.powi(96),
  );
  let lo = f64::from(u32::try_from(lo_bits >> 32).unwrap_or(u32::MAX)).mul_add(
    2f64.powi(32),
    f64::from(u32::try_from(lo_bits & u64::from(u32::MAX)).unwrap_or(u32::MAX)),
  );
  hi + lo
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
  let spec = certified_spec(expected)?;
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
