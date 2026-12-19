#![expect(
  clippy::expect_used,
  clippy::missing_panics_doc,
  reason = "Assertion panics describe test failures"
)]

use base64::{Engine as _, engine::general_purpose::STANDARD};

use super::*;

const PNG: &[u8] = b"\x89PNG\r\n\x1a\n\x00\x00\x00\rIHDR";
const WEBP: &[u8] = b"RIFF\x10\x00\x00\x00WEBPVP8 ";

fn valid_response(scenario: Scenario, animate: bool) -> OrbitalRolloutResponse {
  let spec = certified_spec(scenario).expect("certified spec");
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
    let spec = certified_spec(scenario).expect("spec loads");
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
fn parse_helpers_reject_bad_inputs() {
  assert!((parse_rat("3/4").expect("frac") - 0.75).abs() < 1e-12);
  assert_eq!(parse_rat("1/0"), Err(OrbitalError::Invalid));
  assert_eq!(parse_rat("bad/2"), Err(OrbitalError::Invalid));
  assert_eq!(parse_rat("1/bad"), Err(OrbitalError::Invalid));
  assert_eq!(parse_rat("NaN"), Err(OrbitalError::Invalid));
  assert_eq!(parse_rat("not-a-num"), Err(OrbitalError::Invalid));

  let mut spec = certified_spec(Scenario::Classic).expect("spec");
  spec.masses[0] = 0.0;
  assert_eq!(verify_spec_invariants(&spec), Err(OrbitalError::Invalid));

  let mut spec = certified_spec(Scenario::Classic).expect("spec");
  spec.positions[0][0] += 1.0;
  assert_eq!(verify_spec_invariants(&spec), Err(OrbitalError::Invalid));

  let mut spec = certified_spec(Scenario::Classic).expect("spec");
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
}
