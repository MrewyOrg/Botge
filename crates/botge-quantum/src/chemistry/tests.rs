//! Unit tests for 5-qubit Grover mask planning and 4-site Trotterized Hückel verification.

#![expect(
  clippy::assertions_on_result_states,
  clippy::missing_panics_doc,
  clippy::unwrap_used,
  reason = "Test assertions report invariant failures directly"
)]

use super::*;

#[test]
fn grover_iterations_match_exact_schedule() {
  assert_eq!(grover_iterations(0), 0);
  assert_eq!(grover_iterations(1), 4);
  assert_eq!(grover_iterations(2), 3);
  assert_eq!(grover_iterations(3), 2);
  assert_eq!(grover_iterations(4), 2);
  assert_eq!(grover_iterations(5), 1);
  assert_eq!(grover_iterations(12), 1);
  assert_eq!(grover_iterations(13), 1);
  assert_eq!(grover_iterations(14), 0);
  assert_eq!(grover_iterations(32), 0);
}

#[test]
fn grover_plan_validates_mask_and_sample() {
  assert_eq!(GroverMaskPlan::new(0), Err(QuantumError::Invalid));
  let plan = GroverMaskPlan::new(0b1010_0000).unwrap();
  assert_eq!(plan.request().mask, 0b1010_0000);
  let ok: GroverMaskSample =
    serde_json::from_str(r#"{"mode":"grover_mask","qubits":5,"iterations":3,"index":5}"#).unwrap();
  assert_eq!(plan.resolve(ok), Ok(5));
  let wrong_bit: GroverMaskSample =
    serde_json::from_str(r#"{"mode":"grover_mask","qubits":5,"iterations":3,"index":4}"#).unwrap();
  assert_eq!(plan.resolve(wrong_bit), Err(QuantumError::Invalid));
  let wrong_iter: GroverMaskSample =
    serde_json::from_str(r#"{"mode":"grover_mask","qubits":5,"iterations":1,"index":5}"#).unwrap();
  assert_eq!(plan.resolve(wrong_iter), Err(QuantumError::Invalid));
  let bad_idx: GroverMaskSample =
    serde_json::from_str(r#"{"mode":"grover_mask","qubits":5,"iterations":3,"index":32}"#).unwrap();
  assert_eq!(plan.resolve(bad_idx), Err(QuantumError::Invalid));
  let bad_qubits: GroverMaskSample =
    serde_json::from_str(r#"{"mode":"grover_mask","qubits":4,"iterations":3,"index":5}"#).unwrap();
  assert_eq!(plan.resolve(bad_qubits), Err(QuantumError::Invalid));
}

#[test]
fn huckel4_plan_validates_parameters_and_conservation() {
  let alphas = [0.5, 0.0, 0.0, 1.0];
  let betas = [1.0, 0.8, 1.0];
  assert!(Huckel4Plan::new([f64::NAN, 0.0, 0.0, 0.0], betas, 0.35, 3, 256).is_err());
  assert!(Huckel4Plan::new([5.0, 0.0, 0.0, 0.0], betas, 0.35, 3, 256).is_err());
  assert!(Huckel4Plan::new(alphas, [1.0, 4.1, 1.0], 0.35, 3, 256).is_err());
  assert!(Huckel4Plan::new(alphas, betas, f64::NAN, 3, 256).is_err());
  assert!(Huckel4Plan::new(alphas, betas, 0.0, 3, 256).is_err());
  assert!(Huckel4Plan::new(alphas, betas, 1.1, 3, 256).is_err());
  assert!(Huckel4Plan::new(alphas, betas, 0.35, 0, 256).is_err());
  assert!(Huckel4Plan::new(alphas, betas, 0.35, 5, 256).is_err());
  assert!(Huckel4Plan::new(alphas, betas, 0.35, 3, 8).is_err());
  assert!(Huckel4Plan::new(alphas, betas, 0.35, 3, 513).is_err());

  let plan = Huckel4Plan::new(alphas, betas, 0.35, 3, 256).unwrap();
  assert_eq!(plan.request().shots, 256);
  let ok: Huckel4Sample = serde_json::from_str(
    r#"{"mode":"huckel4","qubits":4,"trotter_steps":3,"shots":256,"site_densities":[0.6,0.4,0.5,0.5],"total_electrons":2.0}"#,
  )
  .unwrap();
  assert_eq!(plan.resolve(ok), Ok([0.6, 0.4, 0.5, 0.5]));
  for bad_json in [
    r#"{"mode":"huckel4","qubits":3,"trotter_steps":3,"shots":256,"site_densities":[0.5,0.5,0.5,0.5],"total_electrons":2.0}"#,
    r#"{"mode":"huckel4","qubits":4,"trotter_steps":2,"shots":256,"site_densities":[0.5,0.5,0.5,0.5],"total_electrons":2.0}"#,
    r#"{"mode":"huckel4","qubits":4,"trotter_steps":3,"shots":128,"site_densities":[0.5,0.5,0.5,0.5],"total_electrons":2.0}"#,
    r#"{"mode":"huckel4","qubits":4,"trotter_steps":3,"shots":256,"site_densities":[0.6,0.6,0.6,0.6],"total_electrons":2.4}"#,
    r#"{"mode":"huckel4","qubits":4,"trotter_steps":3,"shots":256,"site_densities":[0.5,0.5,0.5,0.5],"total_electrons":1.9}"#,
    r#"{"mode":"huckel4","qubits":4,"trotter_steps":3,"shots":256,"site_densities":[-0.1,0.7,0.7,0.7],"total_electrons":2.0}"#,
    r#"{"mode":"huckel4","qubits":4,"trotter_steps":3,"shots":256,"site_densities":[1.1,0.3,0.3,0.3],"total_electrons":2.0}"#,
  ] {
    let bad: Huckel4Sample = serde_json::from_str(bad_json).unwrap();
    assert_eq!(plan.resolve(bad), Err(QuantumError::Invalid), "{bad_json}");
  }
  let mut nan_total = ok;
  nan_total.total_electrons = f64::NAN;
  assert_eq!(plan.resolve(nan_total), Err(QuantumError::Invalid));
  let mut nan_density = ok;
  nan_density.site_densities[0] = f64::NAN;
  assert_eq!(plan.resolve(nan_density), Err(QuantumError::Invalid));
}
