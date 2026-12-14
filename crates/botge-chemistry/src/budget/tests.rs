#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Fixture errors and assertion panics describe test failures"
)]

use super::*;

#[test]
fn budget_caps_pools_and_rejects_under_two() -> anyhow::Result<()> {
  assert_eq!(
    Budget::new(1, 2),
    Err(BudgetError::BasePoolTooSmall { count: 1 })
  );
  assert_eq!(
    Budget::new(2, 1),
    Err(BudgetError::OverlayPoolTooSmall { count: 1 })
  );
  let small = Budget::new(2, 2)?;
  assert_eq!(small.base_pool(), 2);
  assert_eq!(small.overlay_pool(), 2);

  let capped_both = Budget::new(5000, 500)?;
  assert_eq!(capped_both.base_pool(), 1024);
  assert_eq!(capped_both.overlay_pool(), 128);
  assert!(
    BudgetError::BasePoolTooSmall { count: 1 }
      .to_string()
      .contains("base")
  );
  assert!(
    BudgetError::OverlayPoolTooSmall { count: 0 }
      .to_string()
      .contains("overlay")
  );
  Ok(())
}

#[test]
fn matches_lean_spec_budget_and_atlas() -> anyhow::Result<()> {
  // Embedded at compile time so Miri stays isolated from filesystem I/O.
  let spec: serde_json::Value =
    serde_json::from_str(include_str!("../../../../chemistry/proofs/spec.json"))?;
  let budget = spec
    .get("budget")
    .and_then(serde_json::Value::as_object)
    .ok_or_else(|| anyhow::anyhow!("missing budget object in chemistry/proofs/spec.json"))?;
  assert_eq!(
    budget.get("min_pool").and_then(serde_json::Value::as_u64),
    Some(u64::try_from(MIN_POOL)?)
  );
  assert_eq!(
    budget
      .get("max_base_pool")
      .and_then(serde_json::Value::as_u64),
    Some(u64::try_from(MAX_BASE_POOL)?)
  );
  assert_eq!(
    budget
      .get("max_overlay_pool")
      .and_then(serde_json::Value::as_u64),
    Some(u64::try_from(MAX_OVERLAY_POOL)?)
  );
  assert_eq!(
    budget.get("atlas_size").and_then(serde_json::Value::as_u64),
    Some(u64::from(crate::ATLAS_SIZE))
  );
  Ok(())
}
