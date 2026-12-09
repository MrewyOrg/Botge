//! Checks the Fejér kernel against the simulated Born law on small registers.

#![expect(
  clippy::missing_panics_doc,
  reason = "Assertion panics describe test failures"
)]

use botge_quantum_certificate::{Config, State, admissible};

#[test]
fn probabilities_are_normalized_on_every_admissible_width() {
  let configs = admissible()
    .into_iter()
    .filter(|config| config.qubits() <= 6)
    .collect::<Vec<_>>();
  assert_ne!(configs.len(), 0);
  for config in configs {
    let total: botge_quantum_certificate::Interval =
      State::closed_form(config).probabilities().into_iter().sum();
    assert!(
      total.contains(1.0) && total.width() < 1e-8,
      "{config:?}: {total:?}"
    );
  }
}

#[test]
fn dirichlet_and_fourier_matrix_agree() {
  for config in [
    Config::new(2, 2, 3),
    Config::new(3, 1, 6),
    Config::new(1, 3, 1),
  ] {
    assert!(
      State::closed_form(config).overlaps(&State::gate_by_gate(config)),
      "{config:?}"
    );
  }
}
