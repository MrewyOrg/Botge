//! Pins the closed forms and the reflected projection to values the Python sidecar produced.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Fixture errors and assertion panics describe test failures"
)]

use super::*;
use crate::{Diagram, Frequency, Horizon, Slices};

fn config(slices: i64, horizon: i64, omega: Frequency) -> anyhow::Result<LatticeConfig> {
  Ok(LatticeConfig {
    slices: Slices::try_from(slices)?,
    horizon: Horizon::try_from(horizon)?,
    omega,
    diagram: Diagram::Omit,
  })
}

#[test]
fn grid_and_reflected_projection_match_the_sidecar_bit_for_bit() {
  assert_eq!(
    grid_coord(24, 2).to_bits(),
    (-1.652_173_913_043_478_3_f64).to_bits()
  );
  assert_eq!(
    grid_coord(24, 19).to_bits(),
    1.304_347_826_086_956_5_f64.to_bits()
  );
  assert_eq!(grid_coord(1024, 0), -2.0);
  assert_eq!(grid_coord(1024, 1023), 2.0);
  // `(pool_size, phi, index)` triples from `measure.project_worldline`.
  let cases = [
    (24, 0.173_913_043_478_260_86, 13),
    (24, -1.826_086_956_521_739_2, 1),
    (1024, 2.001_955_034_213_098_7, 1023),
    (1024, -6.123, 992),
    (17, 5.75, 1),
    (17, -3.99, 8),
    (1024, 0.001_955_034_213_098_729, 512),
    (2, 0.0, 1),
    (2, -1e-7, 0),
  ];
  for (pool_size, phi, index) in cases {
    assert!(projects_to(pool_size, phi, index), "{phi} -> {index}");
    assert!(
      !projects_to(pool_size, phi, index + 1),
      "{phi} -> {index} + 1"
    );
  }
}

#[test]
fn reflection_is_identity_inside_and_mirrors_at_both_walls() {
  for phi in [-2.0, -1.25, 0.0, 0.5, 2.0] {
    assert_eq!(reflect_field(phi), phi);
  }
  assert!(close(reflect_field(2.5), 1.5));
  assert!(close(reflect_field(-2.5), -1.5));
  assert_eq!(reflect_field(6.0), -2.0);
  for phi in [-7.3, -3.1, -0.4, 1.9, 2.6, 5.5] {
    let folded = reflect_field(phi);
    assert!((-2.0..=2.0).contains(&folded));
    assert!(close(reflect_field(-4.0 - phi), folded));
    assert!(close(reflect_field(4.0 - phi), folded));
    assert!(close(reflect_field(phi + 8.0), folded));
  }
}

#[test]
fn closed_forms_match_the_sidecar() -> anyhow::Result<()> {
  // `(pool, start, end, N, T, ω)` rows with `(a, κ, D_N/D_∞, S_cl, ⟨φ²⟩_N, ⟨φ²⟩_∞, φ_cl mid)`.
  let rows = [
    (
      (24, 2, 19, 7, 2, Frequency::One),
      [
        0.25,
        0.997_413_975_371_541_9,
        1.006_580_636_131_804,
        2.918_965_559_672_580_3,
        0.390_069_150_523_937_87,
        0.393_499_515_531_425_7,
        -0.112_927_123_829_159_3,
      ],
    ),
    (
      (1024, 0, 1023, 2, 4, Frequency::Half),
      [
        1.333_333_333_333_333_3,
        0.491_175_225_355_887_65,
        1.045_685_380_276_781_8,
        2.795_698_924_731_183,
        0.992_235_651_965_100_6,
        0.761_594_155_955_764_7,
        0.580_645_161_290_322_6,
      ],
    ),
    (
      (17, 8, 8, 14, 1, Frequency::Two),
      [
        0.066_666_666_666_666_67,
        1.998_521_473_666_586_6,
        1.001_877_299_345_646_8,
        0.0,
        0.189_287_052_978_548_5,
        0.190_398_538_988_941_19,
        0.0,
      ],
    ),
  ];
  for ((pool, start, end, slices, horizon, omega), expected) in rows {
    let lattice = Lattice::new(
      config(slices, horizon, omega)?,
      grid_coord(pool, start),
      grid_coord(pool, end),
    );
    let classical = lattice.classical_path();
    let [step, kappa, ratio, action, discrete, continuum, middle]: [f64; 7] = expected;
    assert_eq!(lattice.step().to_bits(), step.to_bits());
    assert!(close(lattice.kappa(), kappa));
    assert!(close(lattice.prefactor_ratio(), ratio));
    assert!(close(lattice.action(&classical), action));
    assert!(close(lattice.discrete_observable(), discrete));
    assert!(close(lattice.continuum_observable(), continuum));
    let mid = classical
      .get(usize::from(lattice.slices / 2))
      .copied()
      .unwrap_or(f64::NAN);
    assert!(close(mid, middle));
  }
  Ok(())
}

#[test]
fn tolerance_is_relative_above_one_and_absolute_below() {
  assert!(close(1e6, 1e6 + 1e-4));
  assert!(!close(1e6, 1e6 + 1e-2));
  assert!(close(1e-12, 0.0));
  assert!(!close(1e-8, 0.0));
}
