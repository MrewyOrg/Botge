//! Proves Proposition 4.3 and Table 1 of `quantum/docs/botge-quantum.tex` by interval arithmetic
//! across all 414 admissible configurations (computer-assisted certificate).
//!
//! Every metric is an enclosure of the exact real value, so each assertion below is a proof: a
//! bound holds when the whole enclosure satisfies it, and a configuration attains a minimum when
//! its enclosure lies strictly below every other configuration's.

#![expect(
  clippy::missing_panics_doc,
  reason = "Assertion panics describe test failures"
)]

use botge_quantum_certificate::{Config, Interval, Metrics, arg_min, collision_entropy, sweep};

#[test]
fn all_414_configurations_meet_the_certificate() {
  let metrics = sweep();
  assert_eq!(metrics.len(), 414);
  for metric in &metrics {
    assert!(
      metric.total.contains(1.0) && metric.total.width() < 1e-9,
      "{:?} is not normalized: {:?}",
      metric.config,
      metric.total
    );
  }

  let check =
    |key: &dyn Fn(&Metrics) -> Interval, expected: Config, holds: &dyn Fn(&Metrics) -> bool| {
      let found = arg_min(&metrics, key);
      assert_eq!(
        found.map(|m| m.config),
        Some(expected),
        "{expected:?} is not the provable unique minimizer"
      );
      assert!(
        found.is_some_and(holds),
        "{expected:?} misses its certified bound"
      );
    };
  let one = Interval::point(1.0);
  check(&|m| m.acceptance, Config::new(9, 7, 6), &|m| {
    m.acceptance.within(0.260_070, 5e-7)
      && (one / m.acceptance).at_most(3.846)
      && (one - m.acceptance).powi(256).within(3.26e-34, 5e-37)
  });
  check(&|m| m.half_quadrant, Config::new(10, 6, 3), &|m| {
    m.half_quadrant.within(0.250_436, 5e-7)
  });
  let overlay_floor = metrics
    .iter()
    .map(|m| m.overlay_acceptance.lo())
    .fold(f64::INFINITY, f64::min);
  check(&|m| m.base_acceptance, Config::new(10, 2, 4), &|m| {
    m.base_acceptance.at_least(0.500_732)
      && m.base_acceptance.within(0.500_732, 5e-7)
      && m.base_acceptance.hi() <= overlay_floor
  });
  check(&|m| m.overlay_acceptance, Config::new(2, 7, 4), &|m| {
    m.overlay_acceptance.at_least(0.505_845)
  });
  check(&Metrics::min_entropy, Config::new(2, 2, 5), &|m| {
    m.min_entropy().at_least(0.9787)
  });
  check(&|m| -m.ratio, Config::new(10, 4, 6), &|m| {
    m.ratio.at_most(3.645)
  });
  check(&|m| m.mutual_information, Config::new(1, 1, 1), &|m| {
    m.mutual_information.at_least(0.077_44)
  });
  check(&|m| m.conditional_entropy, Config::new(10, 1, 6), &|m| {
    m.conditional_entropy.at_least(0.5807)
  });
  check(&|m| m.min_probability, Config::new(10, 5, 1), &|m| {
    m.min_probability.at_least(7.928e-12)
  });

  let sixteen: Vec<Metrics> = metrics
    .iter()
    .filter(|m| m.config.qubits() == 16)
    .cloned()
    .collect();
  let widest = arg_min(&sixteen, Metrics::min_entropy);
  assert_eq!(widest.map(|m| m.config), Some(Config::new(10, 6, 1)));
  assert!(widest.is_some_and(|m| {
    m.overlay_entropy.is_below(m.base_entropy) && m.min_entropy().at_least(0.9895)
  }));
}

#[test]
fn large_registers_keep_strong_correlation_and_conditional_diversity() {
  let mid = Metrics::new(Config::new(9, 7, 3));
  let deep = Metrics::new(Config::new(9, 7, 6));
  assert!(mid.mutual_information.within(0.9630, 5e-5));
  assert!(deep.mutual_information.within(1.5916, 5e-5));
  assert!(mid.median_effective_outcomes.within(67.9, 0.05));
}

#[test]
fn table_one_rows_match_the_simulation() {
  // (n_b, n_o, L, S₂, p_A^min, min H/n, max/min ratio, I(B; O), min P_L)
  let rows = [
    (1, 1, 3, 0.1734, 1.0000, 1.0000, 1.00, 0.1702, 1.31e-1),
    (3, 2, 3, 0.8030, 0.5556, 0.9859, 1.79, 0.6388, 1.70e-3),
    (5, 4, 3, 2.4838, 0.3885, 0.9893, 2.32, 0.6737, 4.68e-6),
    (8, 6, 3, 4.3829, 0.2728, 0.9922, 2.85, 0.8780, 4.02e-9),
    (9, 7, 3, 5.3623, 0.2619, 0.9933, 2.86, 0.9630, 8.49e-11),
    (10, 6, 3, 4.3830, 0.2687, 0.9922, 3.06, 0.8785, 1.16e-10),
    (9, 7, 5, 5.7714, 0.2657, 0.9924, 3.07, 1.0742, 8.67e-10),
    (9, 7, 6, 5.9392, 0.2601, 0.9919, 3.23, 1.5916, 2.79e-10),
  ];
  let min_p_half_ulps = [5e-4, 5e-6, 5e-9, 5e-12, 5e-14, 5e-13, 5e-13, 5e-13];
  for ((base, overlay, level, s2, acceptance, min_entropy, ratio, information, min_p), half_ulp) in
    rows.into_iter().zip(min_p_half_ulps)
  {
    let config = Config::new(base, overlay, level);
    let metric = Metrics::new(config);
    assert!(collision_entropy(config).within(s2, 5e-5), "{config:?} S₂");
    assert!(metric.acceptance.within(acceptance, 5e-5), "{config:?} p_A");
    assert!(
      metric.min_entropy().within(min_entropy, 5e-5),
      "{config:?} H/n"
    );
    assert!(metric.ratio.within(ratio, 5e-3), "{config:?} ratio");
    assert!(
      metric.mutual_information.within(information, 5e-5),
      "{config:?} I(B; O)"
    );
    assert!(
      metric.min_probability.within(min_p, half_ulp),
      "{config:?} min P_L"
    );
  }
}
