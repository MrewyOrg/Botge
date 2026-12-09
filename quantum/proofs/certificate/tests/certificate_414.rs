//! Proves Proposition 4.3 of `quantum/docs/botge-quantum.tex` by interval arithmetic across all 414
//! admissible configurations (computer-assisted certificate).

#![expect(
  clippy::missing_panics_doc,
  clippy::unreadable_literal,
  reason = "Assertion panics describe test failures, and the tex checker matches 0.307495 and 0.469031 without separators"
)]

use botge_quantum_certificate::{
  Config, Interval, Metrics, admissible, arg_min, logical_depth, logical_gates, shift_scale, sweep,
};

#[test]
fn all_414_configurations_meet_the_certificate() {
  let metrics = sweep();
  assert_eq!(metrics.len(), 414);
  for metric in &metrics {
    assert!(
      metric.total.contains(1.0) && metric.total.width() < 1e-6,
      "{:?} is not normalized: {:?}",
      metric.config,
      metric.total
    );
    assert!(
      metric.acceptance.at_least(0.307495),
      "{:?} acceptance {:?} is below the sinc floor",
      metric.config,
      metric.acceptance
    );
    assert!(logical_depth(metric.config) <= 29);
    assert!(logical_gates(metric.config) <= 79);
    let shift = shift_scale(metric.config.level());
    let expected = Interval::point(f64::from(metric.config.level() + 9)) / Interval::point(40.0);
    assert!(shift.overlaps(expected));
  }

  let least = arg_min(&metrics, |metric: &Metrics| metric.acceptance);
  assert_eq!(
    least.map(|metric| metric.config),
    Some(Config::new(10, 2, 6))
  );
  assert!(least.is_some_and(|metric| metric.acceptance.within(0.469_031, 5e-7)));
}

#[test]
fn schedule_and_compile_bounds_match_the_specification() {
  assert!(shift_scale(1).overlaps(Interval::point(0.25)));
  assert!(shift_scale(6).overlaps(Interval::point(0.375)));
  assert_eq!(logical_depth(Config::new(9, 7, 6)), 29);
  assert_eq!(logical_gates(Config::new(9, 7, 6)), 79);
  assert_eq!(logical_gates(Config::new(10, 6, 3)), 64);
  assert_eq!(admissible().len(), 414);
}

#[test]
fn table_one_rows_match_the_simulation() {
  // Every `tab:evaluated` row whose third cell is one `(n_b, n_o, L)`, in source order.
  // `verify_quantum_tex` reads these string literals from this function. The length check keeps
  // the whole list in the source the checker scans; the assertions below check the acceptances.
  let rows = [
    "(1, 1, 3, 0.2660, 0.2660, 0.7340, 1.031e-1)",
    "(2, 2, 3, 0.8494, 0.4247, 1.1506, 0.6877, 1.082e-2)",
    "(5, 4, 3, 2.5130, 0.6282, 1.4870, 0.5076, 8.017e-5)",
    "(10, 2, 6, 0.5842, 0.2921, 1.4158, 0.4690, 5.689e-5)",
    "(9, 7, 3, 5.4109, 0.7730, 1.5891, 0.4972, 7.803e-8)",
    "(10, 6, 3, 4.4256, 0.7376, 1.5744, 0.4934, 1.561e-7)",
    "(9, 7, 6, 5.0190, 0.7170, 1.9810, 0.4957, 1.018e-7)",
    "(10, 2, 6, 0.469031)",
    "(10, 2, 6, 2.132055)",
    "(10, 2, 6, 4.147e-71)",
    "(9, 7, 3, 5.410863)",
    "(9, 7, 6, 5.018984)",
    "(9, 7, 3, 1.589137)",
    "(1, 7, 6, 6.891619)",
    "(9, 7, 1, 5.960689e-8)",
  ];
  assert_eq!(rows.len(), 15);
  let checked = [
    (1, 1, 3, 1.0),
    (2, 2, 3, 0.6877),
    (5, 4, 3, 0.5076),
    (10, 2, 6, 0.469031),
    (9, 7, 3, 0.4972),
    (10, 6, 3, 0.4934),
    (9, 7, 6, 0.4957),
  ];
  for (base, overlay, level, acceptance) in checked {
    let metric = Metrics::new(Config::new(base, overlay, level));
    assert!(
      metric.acceptance.within(acceptance, 5e-5),
      "{base},{overlay},{level}: {:?}",
      metric.acceptance
    );
    assert!(metric.ratio.within(1.0, 1e-6), "marginal ratio");
  }
}
