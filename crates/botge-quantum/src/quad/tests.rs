//! Unit tests for 4-party Spectral GHZ planning, GM-QAOA-1 plans, and signed Fejér wraps.

#![expect(
  clippy::missing_panics_doc,
  clippy::unwrap_used,
  reason = "Test assertions describe failures directly"
)]

use botge_test_support::example;

use super::*;
use crate::{Budget, Plan, Pools};

fn overlay(name: &str, id: &str) -> Emote {
  let mut emote = example(name, id);
  emote.overlaying = true;
  emote
}

fn catalog(bases: usize, overlays: usize) -> Vec<Emote> {
  let mut emotes = Vec::with_capacity(bases + overlays);
  for i in 0..bases {
    emotes.push(example(&format!("Base{i}"), &format!("b{i}")));
  }
  for i in 0..overlays {
    emotes.push(overlay(&format!("Over{i}"), &format!("o{i}")));
  }
  emotes
}

#[test]
fn signed_cyclic_displacement_wraps_into_unit_interval() {
  assert!((signed_cyclic_displacement(0, 0, 1) - 0.0).abs() < 1e-12);
  assert!((signed_cyclic_displacement(0, 0, 8) - 0.0).abs() < 1e-12);
  assert!((signed_cyclic_displacement(1, 0, 8) - 0.25).abs() < 1e-12);
  assert!((signed_cyclic_displacement(7, 0, 8) - (-0.25)).abs() < 1e-12);
  assert!((signed_cyclic_displacement(4, 0, 8) - 1.0).abs() < 1e-12);
  assert!((signed_cyclic_displacement(5, 0, 8) - (-0.75)).abs() < 1e-12);
  assert!((signed_cyclic_displacement(2, 3, 4) - (-0.5)).abs() < 1e-12);
}

#[test]
fn quad_budget_caps_within_sixteen_qubits() {
  let small = crate::QuadBudget::new(2, 2).unwrap();
  assert_eq!(small.qubits(), 4);
  assert_eq!(small.base_pool(), 2);
  assert_eq!(small.overlay_pool(), 2);

  let large = crate::QuadBudget::new(100, 100).unwrap();
  assert_eq!(large.base_bits(), 5);
  assert_eq!(large.overlay_bits(), 3);
  assert_eq!(large.base_pool(), 32);
  assert_eq!(large.overlay_pool(), 8);
  assert_eq!(large.qubits(), 16);

  assert_eq!(
    crate::QuadBudget::new(1, 4),
    Err(crate::BudgetError::BasePoolTooSmall { count: 1 })
  );
  assert_eq!(
    crate::QuadBudget::new(4, 1),
    Err(crate::BudgetError::OverlayPoolTooSmall { count: 1 })
  );
}

#[test]
fn quad_plan_resolves_both_width_orderings_and_rejects_bad_samples() {
  for (bases, overlays, b1, o1, b2, o2) in [(8, 4, 3, 1, 5, 2), (2, 8, 1, 6, 0, 5)] {
    let items = catalog(bases, overlays);
    let pools = QuadPools::new(&items).unwrap();
    assert_eq!(pools.base().len(), bases);
    assert_eq!(pools.overlay().len(), overlays);
    let plan = QuadPlan::new(pools, Steps::try_from(4).unwrap());
    let req = plan.request();
    assert_eq!(req.base_pool_size, u32::try_from(bases).unwrap());
    assert_eq!(req.overlay_pool_size, u32::try_from(overlays).unwrap());
    let qubits = plan.pools.budget().qubits();
    let sample: QuadSample = serde_json::from_value(serde_json::json!({
      "mode": "entangle_quad",
      "qubits": qubits,
      "base1_index": b1,
      "overlay1_index": o1,
      "base2_index": b2,
      "overlay2_index": o2,
    }))
    .unwrap();
    let sel = plan.resolve(&sample).unwrap();
    assert_eq!(sel.qubits(), qubits);
    assert_eq!(sel.steps().get(), 4);
    assert_eq!(
      sel.emotes(),
      [sel.base1(), sel.overlay1(), sel.base2(), sel.overlay2()]
    );
    assert!((-1.0..=1.0).contains(&sel.displacement_pair1()));
    assert!((-1.0..=1.0).contains(&sel.displacement_pair2()));
    assert!((-1.0..=1.0).contains(&sel.displacement_bases()));

    let bad_qubits: QuadSample = serde_json::from_value(serde_json::json!({
      "mode": "entangle_quad",
      "qubits": qubits + 2,
      "base1_index": 0,
      "overlay1_index": 0,
      "base2_index": 0,
      "overlay2_index": 0,
    }))
    .unwrap();
    assert_eq!(plan.resolve(&bad_qubits), Err(QuantumError::Invalid));

    let bad_idx: QuadSample = serde_json::from_value(serde_json::json!({
      "mode": "entangle_quad",
      "qubits": qubits,
      "base1_index": bases,
      "overlay1_index": 0,
      "base2_index": 0,
      "overlay2_index": 0,
    }))
    .unwrap();
    assert_eq!(plan.resolve(&bad_idx), Err(QuantumError::Invalid));
  }
}

#[test]
fn part_one_selection_exposes_displacement_and_metadata() {
  let items = catalog(4, 2);
  let pools = Pools::new(&items).unwrap();
  assert_eq!(Budget::new(4, 2).unwrap().qubits(), 3);
  let plan = Plan::new(pools, Steps::try_from(2).unwrap());
  let sample: crate::Sample = serde_json::from_value(serde_json::json!({
    "mode": "entangle",
    "qubits": 3,
    "base_index": 3,
    "overlay_index": 0,
  }))
  .unwrap();
  let sel = plan.resolve(&sample).unwrap();
  assert_eq!(sel.qubits(), 3);
  assert_eq!(sel.steps().get(), 2);
  assert_eq!(sel.displacement(), 1.0);

  let swapped_items = catalog(2, 4);
  let swapped_pools = Pools::new(&swapped_items).unwrap();
  let swapped_plan = Plan::new(swapped_pools, Steps::default());
  let swapped_sample: crate::Sample = serde_json::from_value(serde_json::json!({
    "mode": "entangle",
    "qubits": 3,
    "base_index": 1,
    "overlay_index": 2,
  }))
  .unwrap();
  let swapped_sel = swapped_plan.resolve(&swapped_sample).unwrap();
  assert_eq!(swapped_sel.displacement(), 0.0);
}

#[test]
fn qaoa_plan_validates_costs_and_resolves_selection() {
  assert_eq!(QaoaPlan::new(vec![1.0]).err(), Some(QuantumError::Invalid));
  assert_eq!(
    QaoaPlan::new(vec![1.0; 25]).err(),
    Some(QuantumError::Invalid)
  );
  assert_eq!(
    QaoaPlan::new(vec![1.0, -0.1]).err(),
    Some(QuantumError::Invalid)
  );
  assert_eq!(
    QaoaPlan::new(vec![1.0, f64::NAN]).err(),
    Some(QuantumError::Invalid)
  );
  let plan = QaoaPlan::new(vec![1.0, 2.0, 3.0, 4.0, 5.0, 6.0]).unwrap();
  assert_eq!(plan.request().costs.len(), 6);
  let sample: QaoaSample = serde_json::from_value(serde_json::json!({
    "mode": "qaoa_schedule",
    "qubits": 3,
    "schedule_index": 2,
  }))
  .unwrap();
  let sel = plan.resolve(sample).unwrap();
  assert_eq!(sel.schedule_index(), 2);
  assert_eq!(sel.qubits(), 3);
  assert!((sel.cost() - 3.0).abs() < 1e-12);
  assert!((sel.uniform_mean_cost() - 3.5).abs() < 1e-12);

  let bad_bits: QaoaSample = serde_json::from_value(serde_json::json!({
    "mode": "qaoa_schedule",
    "qubits": 2,
    "schedule_index": 0,
  }))
  .unwrap();
  assert_eq!(plan.resolve(bad_bits), Err(QuantumError::Invalid));

  let oob: QaoaSample = serde_json::from_value(serde_json::json!({
    "mode": "qaoa_schedule",
    "qubits": 3,
    "schedule_index": 6,
  }))
  .unwrap();
  assert_eq!(plan.resolve(oob), Err(QuantumError::Invalid));
}
