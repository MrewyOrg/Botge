//! Checks the derived metrics against the uniform marginals of the Fejér law.

#![expect(
  clippy::missing_panics_doc,
  reason = "Assertion panics describe test failures"
)]

use super::*;

#[test]
fn two_by_two_metrics_have_uniform_marginals() {
  for level in 1..=6 {
    let metrics = Metrics::new(Config::new(1, 1, level));
    assert!(metrics.total.contains(1.0));
    assert!(metrics.base_entropy.contains(1.0) && metrics.overlay_entropy.contains(1.0));
    assert!(metrics.ratio.within(1.0, 1e-9), "L = {level}");
    assert!(metrics.acceptance.contains(1.0));
  }
}

#[test]
fn median_brackets_the_middle_order_statistics() {
  let values = [
    Interval::from_bounds(3.0, 3.5),
    Interval::from_bounds(1.0, 1.5),
    Interval::from_bounds(2.0, 2.5),
    Interval::from_bounds(4.0, 4.5),
  ];
  let middle = median(&values);
  assert!(middle.contains(2.5) && middle.contains(3.0) && middle.width() < 0.5 + 1e-12);
  assert!(median(&values[..3]).contains(2.0));
}

#[test]
fn arg_min_requires_a_provably_unique_minimizer() {
  let metrics: Vec<Metrics> = [3, 1, 2]
    .into_iter()
    .map(|level| Metrics::new(Config::new(1, 1, level)))
    .collect();
  // Mutual information falls as `s_L` moves toward `1/2`, so level 3 is the unique minimum.
  let found = arg_min(&metrics, |m| m.mutual_information);
  assert_eq!(found.map(|m| m.config.level()), Some(3));
  assert!(arg_min(&metrics, |_| Interval::point(1.0)).is_none());
  assert!(arg_min(&[], |m: &Metrics| m.total).is_none());
}
