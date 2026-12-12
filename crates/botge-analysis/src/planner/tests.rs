//! Exercises path-integral request construction, response validation, and worldline accessors.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Exact lattice parameter assertions and test fixtures"
)]

use std::collections::BTreeMap;

use anyhow::Context as _;
use base64::{Engine as _, engine::general_purpose::STANDARD};
use botge_domain::emotes::Source;

use super::*;

fn sample_emote(id: &str, name: &str) -> Emote {
  Emote {
    id: id.into(),
    name: name.into(),
    source: Source::SevenTv,
    image: format!("https://cdn.7tv.app/emote/{id}/2x.webp"),
    sizes: BTreeMap::new(),
    animated: false,
    overlaying: false,
    tags: Vec::new(),
    added: false,
  }
}

fn valid_response(start: u16, end: u16, diagram: Option<String>) -> PathIntegralResponse {
  PathIntegralResponse {
    trajectory: vec![start, 0, 1, end],
    start_coord: -2.0,
    end_coord: 2.0,
    interior_coords: vec![-0.8, 0.7],
    classical_coords: vec![-0.6, 0.6],
    step_size: 2.0 / 3.0,
    dispersion_kappa: 1.0,
    prefactor_ratio: 1.04,
    classical_action: 1.2,
    sample_action: 1.5,
    discrete_observable: 0.4,
    continuum_observable: 0.39,
    diagram_png_b64: diagram,
  }
}

#[test]
fn resolves_valid_worldline_and_rejects_mismatches() -> anyhow::Result<()> {
  let e0 = sample_emote("e0", "KEKW");
  let e1 = sample_emote("e1", "Pog");
  let e2 = sample_emote("e2", "Sadge");
  let ineligible = sample_emote("e_other", "Other");
  let emotes = [e0.clone(), e1, e2.clone()];
  let pool = Pool::new(&emotes)?;
  let start_idx = pool.index_of(&e0).context("start index")?;
  let end_idx = pool.index_of(&e2).context("end index")?;

  assert_eq!(
    Plan::new(pool.clone(), &ineligible, &e2, LatticeConfig::default()).err(),
    Some(PoolError::EndpointNotEligible)
  );
  assert_eq!(
    Plan::new(pool.clone(), &e0, &ineligible, LatticeConfig::default()).err(),
    Some(PoolError::EndpointNotEligible)
  );

  let plan = Plan::new(
    pool.clone(),
    &e0,
    &e2,
    LatticeConfig {
      slices: Slices::try_from(2)?,
      horizon: Horizon::default(),
      omega: Frequency::One,
      diagram: Diagram::Include,
    },
  )?;
  let req = plan.request();
  assert_eq!(req.pool_size, 3);
  assert_eq!(req.start_index, start_idx);
  assert_eq!(req.end_index, end_idx);
  assert_eq!(req.slices, 2);
  assert_eq!(req.horizon, 2);
  assert_eq!(req.omega, 1.0);
  assert!(req.include_diagram);

  let fake_png = STANDARD.encode(b"\x89PNG\r\n\x1a\nfake");
  let worldline = plan.resolve(valid_response(start_idx, end_idx, Some(fake_png.clone())))?;
  assert_eq!(worldline.emotes().len(), 4);
  assert_eq!(worldline.start().id, "e0");
  assert_eq!(worldline.end().id, "e2");
  assert_eq!(worldline.slices().get(), 2);
  assert_eq!(worldline.horizon().get(), 2);
  assert_eq!(worldline.omega(), Frequency::One);
  assert!(worldline.to_string().contains("KEKW"));
  assert!(worldline.diagram_png().is_some());

  // Missing diagram when requested fails.
  assert_eq!(
    plan
      .resolve(valid_response(start_idx, end_idx, None))
      .err()
      .context("expected Invalid")?,
    AnalysisError::Invalid
  );

  // Diagram::Omit accepts None and rejects unexpected Some.
  let omit_plan = Plan::new(
    pool,
    &e0,
    &e2,
    LatticeConfig {
      slices: Slices::try_from(2)?,
      horizon: Horizon::default(),
      omega: Frequency::One,
      diagram: Diagram::Omit,
    },
  )?;
  let unplotted = omit_plan.resolve(valid_response(start_idx, end_idx, None))?;
  assert!(unplotted.diagram_png().is_none());
  assert_eq!(
    omit_plan
      .resolve(valid_response(start_idx, end_idx, Some(fake_png)))
      .err(),
    Some(AnalysisError::Invalid)
  );
  Ok(())
}

#[test]
fn rejects_out_of_range_trajectories_and_non_finite_metrics() -> anyhow::Result<()> {
  let e0 = sample_emote("e0", "KEKW");
  let e1 = sample_emote("e1", "Pog");
  let e2 = sample_emote("e2", "Sadge");
  let emotes = [e0.clone(), e1, e2.clone()];
  let pool = Pool::new(&emotes)?;
  let start_idx = pool.index_of(&e0).context("start index")?;
  let end_idx = pool.index_of(&e2).context("end index")?;
  let omit_plan = Plan::new(
    pool,
    &e0,
    &e2,
    LatticeConfig {
      slices: Slices::try_from(2)?,
      horizon: Horizon::default(),
      omega: Frequency::One,
      diagram: Diagram::Omit,
    },
  )?;

  // Trajectory shape, bounds, and floating-point invariant rejections.
  let mut bad = valid_response(start_idx, end_idx, None);
  bad.trajectory = vec![start_idx, 0, end_idx];
  assert_eq!(omit_plan.resolve(bad).err(), Some(AnalysisError::Invalid));

  let mut bad = valid_response(start_idx, end_idx, None);
  bad.trajectory = vec![end_idx, 0, 1, end_idx];
  assert_eq!(omit_plan.resolve(bad).err(), Some(AnalysisError::Invalid));

  let mut bad = valid_response(start_idx, end_idx, None);
  bad.trajectory = vec![start_idx, 0, 1, start_idx];
  assert_eq!(omit_plan.resolve(bad).err(), Some(AnalysisError::Invalid));

  let mut bad = valid_response(start_idx, end_idx, None);
  bad.interior_coords = vec![0.0];
  assert_eq!(omit_plan.resolve(bad).err(), Some(AnalysisError::Invalid));

  let mut bad = valid_response(start_idx, end_idx, None);
  bad.classical_coords = vec![0.0];
  assert_eq!(omit_plan.resolve(bad).err(), Some(AnalysisError::Invalid));

  let mut bad = valid_response(start_idx, end_idx, None);
  bad.trajectory = vec![start_idx, 999, 1, end_idx];
  assert_eq!(omit_plan.resolve(bad).err(), Some(AnalysisError::Invalid));

  let mut bad = valid_response(start_idx, end_idx, None);
  bad.classical_action = f64::NAN;
  assert_eq!(omit_plan.resolve(bad).err(), Some(AnalysisError::Invalid));

  let mut bad = valid_response(start_idx, end_idx, None);
  bad.interior_coords = vec![f64::INFINITY, 0.7];
  assert_eq!(omit_plan.resolve(bad).err(), Some(AnalysisError::Invalid));

  let mut bad = valid_response(start_idx, end_idx, None);
  bad.step_size = 0.0;
  assert_eq!(omit_plan.resolve(bad).err(), Some(AnalysisError::Invalid));

  let mut bad = valid_response(start_idx, end_idx, None);
  bad.dispersion_kappa = 0.0;
  assert_eq!(omit_plan.resolve(bad).err(), Some(AnalysisError::Invalid));

  let mut bad = valid_response(start_idx, end_idx, None);
  bad.prefactor_ratio = 0.0;
  assert_eq!(omit_plan.resolve(bad).err(), Some(AnalysisError::Invalid));

  let mut bad = valid_response(start_idx, end_idx, None);
  bad.discrete_observable = -0.1;
  assert_eq!(omit_plan.resolve(bad).err(), Some(AnalysisError::Invalid));

  let mut bad = valid_response(start_idx, end_idx, None);
  bad.continuum_observable = -0.1;
  assert_eq!(omit_plan.resolve(bad).err(), Some(AnalysisError::Invalid));

  Ok(())
}
