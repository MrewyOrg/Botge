#![expect(
  clippy::expect_used,
  clippy::missing_panics_doc,
  clippy::unwrap_used,
  reason = "Assertion panics describe test failures"
)]

use botge_domain::emotes::Source;

use super::*;
use crate::certified_spec;

const PNG: &[u8] = b"\x89PNG\r\n\x1a\n\x00\x00\x00\rIHDR";
const WEBP: &[u8] = b"RIFF\x10\x00\x00\x00WEBPVP8 ";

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

fn response_for(scenario: Scenario, diagram: bool) -> OrbitalRolloutResponse {
  let spec = certified_spec(scenario).expect("spec");
  OrbitalRolloutResponse {
    scenario,
    initial_energy: spec.exact_energy.unwrap_or(-2.0),
    initial_ang_mom: spec.ang_mom,
    max_energy_drift: 1e-6,
    max_ang_mom_drift: 1e-12,
    min_inertia: spec.sundman_floor + 0.2,
    sundman_floor: spec.sundman_floor,
    min_separation: 0.02,
    final_ftle: 0.8,
    sim_steps: 2500,
    frame_count: 72,
    media_mime: "image/webp".into(),
    media_b64: STANDARD.encode(WEBP),
    diagram_png_b64: diagram.then(|| STANDARD.encode(PNG)),
  }
}

#[test]
fn resolve_tokens_enforces_three_base_bodies() {
  assert_eq!(
    resolve_tokens(&[false, false, false]).expect("3 base"),
    vec![vec![0], vec![1], vec![2]]
  );
  assert_eq!(
    resolve_tokens(&[false, true, false, true, false, true]).expect("3 base + 3 overlays"),
    vec![vec![0, 1], vec![2, 3], vec![4, 5]]
  );
  for bad in [
    vec![false, false],
    vec![false; 7],
    vec![true, false, false],
    vec![false, true, false, true],
    vec![false, false, false, false],
  ] {
    assert_eq!(resolve_tokens(&bad), Err(OrbitalError::Invalid));
  }
}

#[test]
fn plan_request_resolve_and_display_cover_all_overlay_counts() {
  assert_eq!(
    RolloutPlan::new(
      vec![emote("", false), emote("B", false), emote("C", false)],
      RolloutConfig::default()
    )
    .unwrap_err(),
    OrbitalError::Invalid
  );

  for (emotes, expected_note) in [
    (
      vec![emote("A", false), emote("B", false), emote("C", false)],
      "LogH Yoshida-4)",
    ),
    (
      vec![
        emote("A", false),
        emote("H", true),
        emote("B", false),
        emote("C", false),
      ],
      "1 overlay)",
    ),
    (
      vec![
        emote("A", false),
        emote("H1", true),
        emote("B", false),
        emote("H2", true),
        emote("C", false),
      ],
      "2 overlays)",
    ),
  ] {
    let config = RolloutConfig {
      scenario: Scenario::Classic,
      size: Size::default(),
      mode: RenderMode::Animate,
      diagram: Diagram::Include,
    };
    let plan = RolloutPlan::new(emotes.clone(), config).expect("plan");
    assert_eq!(plan.request(&[]).unwrap_err(), OrbitalError::Invalid);
    let thumbs: Vec<Option<Vec<u8>>> = emotes.iter().map(|_| None).collect();
    let req = plan.request(&thumbs).expect("req");
    assert_eq!(req.items.len(), emotes.len());
    assert!(req.include_diagram);
    let verified = plan
      .resolve(response_for(Scenario::Classic, true))
      .expect("verified");
    assert_eq!(verified.emotes().len(), emotes.len());
    assert_eq!(verified.scenario(), Scenario::Classic);
    assert_eq!(verified.size(), Size::default());
    assert_eq!(verified.media(), WEBP);
    assert_eq!(verified.media_mime(), "image/webp");
    assert_eq!(verified.diagram_png(), Some(PNG));
    assert!(verified.to_string().contains(expected_note));
  }

  let plan = RolloutPlan::new(
    vec![emote("A", false), emote("B", false), emote("C", false)],
    RolloutConfig::default(),
  )
  .expect("plan");
  assert_eq!(
    plan
      .resolve(response_for(Scenario::Classic, true))
      .unwrap_err(),
    OrbitalError::Invalid
  );
  let plan = RolloutPlan::new(
    vec![emote("A", false), emote("B", false), emote("C", false)],
    RolloutConfig::default(),
  )
  .expect("plan");
  assert!(
    plan
      .resolve(response_for(Scenario::Classic, false))
      .expect("no diag")
      .diagram_png()
      .is_none()
  );
}
