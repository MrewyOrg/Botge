#![expect(
  clippy::expect_used,
  clippy::missing_panics_doc,
  reason = "Assertion panics describe test failures"
)]

use base64::{Engine as _, engine::general_purpose::STANDARD};
use serde::Deserialize;

use super::*;

const SPEC_JSON: &str = include_str!("../../../../orbital/proofs/spec.json");
const PNG: &[u8] = b"\x89PNG\r\n\x1a\n\x00\x00\x00\rIHDR";
const WEBP: &[u8] = b"RIFF\x10\x00\x00\x00WEBPVP8 ";

#[derive(Debug, Deserialize)]
struct RawSpec {
  constants: RawConstants,
  scenarios: Vec<RawScenario>,
}

#[derive(Debug, Deserialize)]
struct RawConstants {
  num_bodies: usize,
  max_tokens: usize,
  energy_drift_max: String,
  ang_mom_drift_max: String,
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

fn parse_rat(text: &str) -> f64 {
  if let Some((num_s, den_s)) = text.split_once('/') {
    let num: f64 = num_s.parse().expect("rational numerator");
    let den: f64 = den_s.parse().expect("rational denominator");
    num / den
  } else {
    text.parse().expect("scalar value")
  }
}

fn u128_to_f64(value: u128) -> f64 {
  let [
    b0,
    b1,
    b2,
    b3,
    b4,
    b5,
    b6,
    b7,
    b8,
    b9,
    b10,
    b11,
    b12,
    b13,
    b14,
    b15,
  ] = value.to_le_bytes();
  let l0 = f64::from(u32::from_le_bytes([b0, b1, b2, b3]));
  let l1 = f64::from(u32::from_le_bytes([b4, b5, b6, b7]));
  let l2 = f64::from(u32::from_le_bytes([b8, b9, b10, b11]));
  let l3 = f64::from(u32::from_le_bytes([b12, b13, b14, b15]));
  l3.mul_add(
    2f64.powi(96),
    l2.mul_add(2f64.powi(64), l1.mul_add(2f64.powi(32), l0)),
  )
}

fn assert_close(got: f64, want: f64, label: &str) {
  assert!((got - want).abs() <= 1e-15, "{label}: {got} vs {want}");
}

fn valid_response(scenario: Scenario, animate: bool) -> OrbitalRolloutResponse {
  let spec = certified_spec(scenario);
  let (mime, bytes) = if animate {
    ("image/webp", WEBP)
  } else {
    ("image/png", PNG)
  };
  OrbitalRolloutResponse {
    scenario,
    initial_energy: spec.exact_energy.unwrap_or(-2.0),
    initial_ang_mom: spec.ang_mom,
    max_energy_drift: 1e-6,
    max_ang_mom_drift: 1e-12,
    min_inertia: spec.sundman_floor + 0.1,
    sundman_floor: spec.sundman_floor,
    min_separation: 0.01,
    final_ftle: 0.42,
    sim_steps: 1000,
    frame_count: 72,
    media_mime: mime.into(),
    media_b64: STANDARD.encode(bytes),
    diagram_png_b64: Some(STANDARD.encode(PNG)),
  }
}

#[test]
fn certified_scenarios_satisfy_closed_form_invariants() {
  for scenario in [
    Scenario::Classic,
    Scenario::Pythagorean,
    Scenario::UnstableLagrange,
  ] {
    let spec = certified_spec(scenario);
    verify_spec_invariants(&spec).expect("valid invariants");
    if scenario == Scenario::Pythagorean {
      assert!((spec.exact_energy.expect("exact") - (-769.0 / 60.0)).abs() < 1e-12);
      assert_eq!(spec.sundman_floor, 0.0);
    } else {
      assert!(spec.sundman_floor > 0.0);
    }
  }
}

#[test]
fn certified_specs_match_lean_exported_spec_json() {
  let raw: RawSpec = serde_json::from_str(SPEC_JSON).expect("spec.json parses");
  assert_eq!(raw.constants.num_bodies, NUM_BODIES);
  assert_eq!(raw.constants.max_tokens, MAX_TOKENS);
  assert_close(
    parse_rat(&raw.constants.energy_drift_max),
    ENERGY_DRIFT_MAX,
    "energy_drift_max",
  );
  assert_close(
    parse_rat(&raw.constants.ang_mom_drift_max),
    ANG_MOM_DRIFT_MAX,
    "ang_mom_drift_max",
  );

  for scenario in [
    Scenario::Classic,
    Scenario::Pythagorean,
    Scenario::UnstableLagrange,
  ] {
    let entry = raw
      .scenarios
      .iter()
      .find(|item| item.name == scenario.as_str())
      .expect("scenario present in spec.json");
    let spec = certified_spec(scenario);
    for (got, mass) in spec.masses.iter().zip(&entry.masses) {
      assert_close(*got, parse_rat(mass), "mass");
    }
    for (got, pair) in spec.positions.iter().zip(&entry.positions) {
      assert_close(got[0], parse_rat(&pair[0]), "q_x");
      assert_close(got[1], parse_rat(&pair[1]), "q_y");
    }
    for (got, pair) in spec.momenta.iter().zip(&entry.momenta) {
      assert_close(got[0], parse_rat(&pair[0]), "p_x");
      assert_close(got[1], parse_rat(&pair[1]), "p_y");
    }
    assert_close(spec.ang_mom, parse_rat(&entry.ang_mom), "ang_mom");
    assert_close(spec.kinetic, parse_rat(&entry.kinetic), "kinetic");
    assert_close(spec.inertia, parse_rat(&entry.inertia), "inertia");
    assert_close(
      spec.inertia_dot,
      parse_rat(&entry.inertia_dot),
      "inertia_dot",
    );
    assert_eq!(spec.exact_energy.is_some(), entry.exact_energy.is_some());
    if let (Some(got), Some(want)) = (spec.exact_energy, entry.exact_energy.as_deref()) {
      assert_close(got, parse_rat(want), "exact_energy");
    }
    let floor = u128_to_f64(entry.sundman_floor_num) / u128_to_f64(entry.sundman_floor_den);
    assert_close(spec.sundman_floor, floor, "sundman_floor");
  }
}

#[test]
fn verify_spec_invariants_rejects_bad_masses_com_momentum_and_sundman() {
  let mut spec = certified_spec(Scenario::Classic);
  spec.masses[0] = 0.0;
  assert_eq!(verify_spec_invariants(&spec), Err(OrbitalError::Invalid));

  let mut spec = certified_spec(Scenario::Classic);
  spec.masses[0] = f64::NAN;
  assert_eq!(verify_spec_invariants(&spec), Err(OrbitalError::Invalid));

  let mut spec = certified_spec(Scenario::Classic);
  spec.positions[0][0] += 1.0;
  assert_eq!(verify_spec_invariants(&spec), Err(OrbitalError::Invalid));

  let mut spec = certified_spec(Scenario::Classic);
  spec.positions[0][1] += 1.0;
  assert_eq!(verify_spec_invariants(&spec), Err(OrbitalError::Invalid));

  let mut spec = certified_spec(Scenario::Classic);
  spec.momenta[0][0] += 1.0;
  assert_eq!(verify_spec_invariants(&spec), Err(OrbitalError::Invalid));

  let mut spec = certified_spec(Scenario::Classic);
  spec.momenta[0][1] += 1.0;
  assert_eq!(verify_spec_invariants(&spec), Err(OrbitalError::Invalid));

  let mut spec = certified_spec(Scenario::Classic);
  spec.inertia_dot = 100.0;
  assert_eq!(verify_spec_invariants(&spec), Err(OrbitalError::Invalid));
}

#[test]
fn verify_rollout_accepts_valid_and_rejects_bad_diagnostics() {
  let ok_webp = valid_response(Scenario::Classic, true);
  verify_rollout(Scenario::Classic, &ok_webp).expect("valid webp");
  verify_and_decode_media(Scenario::Classic, Some(RenderMode::Animate), &ok_webp)
    .expect("webp mode matches");
  assert_eq!(
    verify_and_decode_media(Scenario::Classic, Some(RenderMode::Strip), &ok_webp),
    Err(OrbitalError::Invalid)
  );

  let ok_strip = valid_response(Scenario::Pythagorean, false);
  verify_and_decode_media(Scenario::Pythagorean, Some(RenderMode::Strip), &ok_strip)
    .expect("strip mode matches");

  assert_eq!(
    verify_rollout(Scenario::UnstableLagrange, &ok_webp),
    Err(OrbitalError::Invalid)
  );

  let mut bad = valid_response(Scenario::Classic, true);
  bad.max_energy_drift = ENERGY_DRIFT_MAX + 0.01;
  assert_eq!(
    verify_rollout(Scenario::Classic, &bad),
    Err(OrbitalError::Invalid)
  );

  let mut bad = valid_response(Scenario::Classic, true);
  bad.media_mime = "image/png".into();
  assert_eq!(
    verify_rollout(Scenario::Classic, &bad),
    Err(OrbitalError::Invalid)
  );

  let mut bad = valid_response(Scenario::Classic, true);
  bad.min_separation = 0.0;
  assert_eq!(
    verify_rollout(Scenario::Classic, &bad),
    Err(OrbitalError::Invalid)
  );

  let mut bad = valid_response(Scenario::Classic, true);
  bad.final_ftle = f64::NAN;
  assert_eq!(
    verify_rollout(Scenario::Classic, &bad),
    Err(OrbitalError::Invalid)
  );

  let mut bad = valid_response(Scenario::Pythagorean, false);
  bad.initial_energy = -1.0;
  assert_eq!(
    verify_rollout(Scenario::Pythagorean, &bad),
    Err(OrbitalError::Invalid)
  );

  let mut bad = valid_response(Scenario::Classic, true);
  bad.diagram_png_b64 = Some(STANDARD.encode(b"bad"));
  assert_eq!(
    verify_rollout(Scenario::Classic, &bad),
    Err(OrbitalError::Invalid)
  );

  let mut bad = valid_response(Scenario::Classic, true);
  bad.initial_energy = f64::NAN;
  assert_eq!(
    verify_rollout(Scenario::Classic, &bad),
    Err(OrbitalError::Invalid)
  );

  let mut bad = valid_response(Scenario::Classic, true);
  bad.initial_ang_mom += 1.0;
  assert_eq!(
    verify_rollout(Scenario::Classic, &bad),
    Err(OrbitalError::Invalid)
  );

  let mut bad = valid_response(Scenario::Classic, true);
  bad.sundman_floor += 1.0;
  assert_eq!(
    verify_rollout(Scenario::Classic, &bad),
    Err(OrbitalError::Invalid)
  );

  let mut bad = valid_response(Scenario::Classic, true);
  bad.max_ang_mom_drift = ANG_MOM_DRIFT_MAX + 1.0;
  assert_eq!(
    verify_rollout(Scenario::Classic, &bad),
    Err(OrbitalError::Invalid)
  );

  let mut bad = valid_response(Scenario::Classic, true);
  bad.min_inertia = -1.0;
  assert_eq!(
    verify_rollout(Scenario::Classic, &bad),
    Err(OrbitalError::Invalid)
  );

  let mut bad = valid_response(Scenario::Classic, true);
  bad.sim_steps = 0;
  assert_eq!(
    verify_rollout(Scenario::Classic, &bad),
    Err(OrbitalError::Invalid)
  );

  let mut bad = valid_response(Scenario::Classic, true);
  bad.frame_count = 0;
  assert_eq!(
    verify_rollout(Scenario::Classic, &bad),
    Err(OrbitalError::Invalid)
  );
}

#[test]
fn verify_rollout_rejects_non_finite_and_negative_bounds() {
  let mutators: [fn(&mut OrbitalRolloutResponse); 7] = [
    |r| r.initial_ang_mom = f64::NAN,
    |r| r.max_energy_drift = -1.0,
    |r| r.max_energy_drift = f64::NAN,
    |r| r.max_ang_mom_drift = -1.0,
    |r| r.max_ang_mom_drift = f64::NAN,
    |r| r.min_inertia = f64::NAN,
    |r| r.min_separation = f64::NAN,
  ];
  for mutate in mutators {
    let mut bad = valid_response(Scenario::Classic, true);
    mutate(&mut bad);
    assert_eq!(
      verify_rollout(Scenario::Classic, &bad),
      Err(OrbitalError::Invalid)
    );
  }
}
