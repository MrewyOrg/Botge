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

fn config(slices: i64, diagram: Diagram) -> anyhow::Result<LatticeConfig> {
  Ok(LatticeConfig {
    slices: Slices::try_from(slices)?,
    horizon: Horizon::default(),
    omega: Frequency::One,
    diagram,
  })
}

/// A response that agrees with every closed form for `plan` and the sampled `interior` slices.
fn valid_response(
  plan: &Plan<'_>,
  interior: &[f64],
  diagram: Option<String>,
) -> PathIntegralResponse {
  let request = plan.request();
  let pool = request.pool_size;
  let start = physics::grid_coord(pool, request.start_index);
  let end = physics::grid_coord(pool, request.end_index);
  let lattice = physics::Lattice::new(plan.config, start, end);
  let classical = lattice.classical_path();
  let projected = interior.iter().map(|&phi| {
    (0..pool)
      .find(|&index| physics::projects_to(pool, phi, index))
      .unwrap_or(u16::MAX)
  });
  PathIntegralResponse {
    trajectory: core::iter::once(request.start_index)
      .chain(projected)
      .chain(core::iter::once(request.end_index))
      .collect(),
    start_coord: start,
    end_coord: end,
    interior_coords: interior.to_vec(),
    classical_coords: classical.clone(),
    step_size: lattice.step(),
    dispersion_kappa: lattice.kappa(),
    prefactor_ratio: lattice.prefactor_ratio(),
    classical_action: lattice.action(&classical),
    sample_action: lattice.action(interior),
    discrete_observable: lattice.discrete_observable(),
    continuum_observable: lattice.continuum_observable(),
    diagram_png_b64: diagram,
  }
}

#[test]
fn resolves_valid_worldline_and_checks_the_diagram() -> anyhow::Result<()> {
  let e0 = sample_emote("e0", "KEKW");
  let e1 = sample_emote("e1", "Pog");
  let e2 = sample_emote("e2", "Sadge");
  let emotes = [e2.clone(), e1, e0.clone()];
  let pool = Pool::new(&emotes, &e0, &e2)?;
  assert_eq!((pool.start_index(), pool.end_index()), (0, 2));

  let plan = Plan::new(pool.clone(), config(2, Diagram::Include)?);
  let req = plan.request();
  assert_eq!(req.pool_size, 3);
  assert_eq!(req.start_index, 0);
  assert_eq!(req.end_index, 2);
  assert_eq!(req.slices, 2);
  assert_eq!(req.horizon, 2);
  assert_eq!(req.omega, 1.0);
  assert!(req.include_diagram);

  // `-3.4` reflects to `-0.6`, which snaps to index 1 rather than piling onto index 0.
  let interior = [-3.4, 0.7];
  let fake_png = STANDARD.encode(b"\x89PNG\r\n\x1a\nfake");
  let response = valid_response(&plan, &interior, Some(fake_png.clone()));
  assert_eq!(response.trajectory, [0, 1, 1, 2]);
  let worldline = plan.resolve(response)?;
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
      .resolve(valid_response(&plan, &interior, None))
      .err()
      .context("expected Invalid")?,
    AnalysisError::Invalid
  );

  // Diagram::Omit accepts None and rejects unexpected Some.
  let omit_plan = Plan::new(pool, config(2, Diagram::Omit)?);
  let unplotted = omit_plan.resolve(valid_response(&omit_plan, &interior, None))?;
  assert!(unplotted.diagram_png().is_none());
  assert_eq!(
    omit_plan
      .resolve(valid_response(&omit_plan, &interior, Some(fake_png)))
      .err(),
    Some(AnalysisError::Invalid)
  );
  Ok(())
}

fn set<T: Copy>(values: &mut [T], index: usize, value: T) {
  if let Some(slot) = values.get_mut(index) {
    *slot = value;
  }
}

fn shift(values: &mut [f64], index: usize, by: f64) {
  if let Some(slot) = values.get_mut(index) {
    *slot += by;
  }
}

#[test]
fn rejects_any_response_that_disagrees_with_the_closed_forms() -> anyhow::Result<()> {
  let e0 = sample_emote("e0", "KEKW");
  let e1 = sample_emote("e1", "Pog");
  let e2 = sample_emote("e2", "Sadge");
  let emotes = [e0.clone(), e1, e2.clone()];
  let plan = Plan::new(Pool::new(&emotes, &e0, &e2)?, config(2, Diagram::Omit)?);
  let interior = [-0.8, 0.7];
  let good = || valid_response(&plan, &interior, None);
  plan.resolve(good())?;

  let tamperings: [fn(&mut PathIntegralResponse); 20] = [
    |r| r.trajectory = vec![0, 1, 2],
    |r| set(&mut r.trajectory, 0, 2),
    |r| set(&mut r.trajectory, 3, 0),
    |r| set(&mut r.trajectory, 1, 999),
    // In range, but not where the sampled slice projects.
    |r| set(&mut r.trajectory, 1, 2),
    |r| r.interior_coords = vec![0.0],
    |r| r.classical_coords = vec![0.0],
    |r| set(&mut r.interior_coords, 0, f64::INFINITY),
    |r| r.classical_action = f64::NAN,
    |r| r.start_coord += 1e-12,
    |r| r.end_coord = 0.0,
    |r| r.step_size = 0.5,
    |r| r.dispersion_kappa *= 1.01,
    |r| r.prefactor_ratio = 1.0,
    |r| shift(&mut r.classical_coords, 1, 1e-3),
    |r| r.classical_action += 1e-3,
    |r| r.sample_action -= 1e-3,
    |r| r.discrete_observable = 0.0,
    |r| r.continuum_observable = -0.1,
    |r| set(&mut r.interior_coords, 1, -0.8),
  ];
  for (at, tamper) in tamperings.iter().enumerate() {
    let mut bad = good();
    tamper(&mut bad);
    assert_eq!(
      plan.resolve(bad).err(),
      Some(AnalysisError::Invalid),
      "tampering {at}"
    );
  }
  Ok(())
}
