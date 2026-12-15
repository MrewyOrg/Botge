//! Closed-form harmonic lattice quantities that every sidecar answer must reproduce.
//!
//! Grid coordinates, the reflecting fold, and the projection repeat the sidecar's floating-point
//! operations in the same order, so they match it bit for bit. Everything else uses the exact
//! Mehler closed forms and is compared with a relative tolerance of `1e-9`.

use core::f64::consts::PI;

use crate::LatticeConfig;

/// Lower field wall.
const FIELD_MIN: f64 = -2.0;
/// Upper field wall.
const FIELD_MAX: f64 = 2.0;
/// Field width `FIELD_MAX - FIELD_MIN`.
const FIELD_SPAN: f64 = 4.0;
/// Fold period `2 (FIELD_MAX - FIELD_MIN)`.
const PERIOD: f64 = 8.0;
/// Relative tolerance for closed-form comparisons.
const TOLERANCE: f64 = 1e-9;

/// Grid coordinate `x_i = -2 + 4 i / (M - 1)` of pool index `index`.
pub(crate) fn grid_coord(pool_size: u16, index: u16) -> f64 {
  FIELD_MIN + FIELD_SPAN * f64::from(index) / f64::from(pool_size.saturating_sub(1).max(1))
}

/// Folds `phi` into `[-2, 2]` with reflecting walls at both ends (period `8`).
pub(crate) fn reflect_field(phi: f64) -> f64 {
  let offset = (phi - FIELD_MIN).rem_euclid(PERIOD);
  let folded = if offset <= FIELD_SPAN {
    offset
  } else {
    PERIOD - offset
  };
  FIELD_MIN + folded
}

/// Whether the worldline projection `π_M(ρ(phi))` lands on `index`.
pub(crate) fn projects_to(pool_size: u16, phi: f64, index: u16) -> bool {
  let clamped = reflect_field(phi).clamp(FIELD_MIN, FIELD_MAX);
  // Adding one half before `floor` rounds to the nearest grid index, as `π_M` does.
  let scaled = (clamped - FIELD_MIN) * f64::from(pool_size.saturating_sub(1)) / FIELD_SPAN + 0.5;
  let index = f64::from(index);
  index <= scaled && scaled < index + 1.0
}

/// Whether `actual` matches `expected` within the relative tolerance.
pub(crate) fn close(actual: f64, expected: f64) -> bool {
  (actual - expected).abs() <= TOLERANCE * actual.abs().max(expected.abs()).max(1.0)
}

/// One admissible harmonic lattice with fixed boundary values.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Lattice {
  slices: u8,
  horizon: f64,
  omega: f64,
  start: f64,
  end: f64,
}

impl Lattice {
  /// Builds the lattice for `config` between grid coordinates `start` and `end`.
  pub(crate) fn new(config: LatticeConfig, start: f64, end: f64) -> Self {
    Self {
      slices: config.slices.get(),
      horizon: f64::from(config.horizon.get()),
      omega: config.omega.as_f64(),
      start,
      end,
    }
  }

  /// Lattice spacing `a = T / (N + 1)`.
  pub(crate) fn step(&self) -> f64 {
    self.horizon / f64::from(self.slices + 1)
  }

  /// Lattice dispersion `κ = (2 / a) asinh(a ω / 2)`.
  pub(crate) fn kappa(&self) -> f64 {
    let a = self.step();
    (2.0 / a) * (a * self.omega / 2.0).asinh()
  }

  fn theta(&self) -> f64 {
    self.kappa() * self.step()
  }

  fn ends(&self) -> f64 {
    f64::from(self.slices + 1)
  }

  /// Classical saddle `φ_cl,j = (x_a sinh((N+1-j)θ) + x_b sinh(jθ)) / sinh((N+1)θ)`.
  pub(crate) fn classical_path(&self) -> Vec<f64> {
    let theta = self.theta();
    let total = (self.ends() * theta).sinh();
    (1..=self.slices)
      .map(|j| {
        let j = f64::from(j);
        self.end.mul_add(
          (j * theta).sinh(),
          self.start * ((self.ends() - j) * theta).sinh(),
        ) / total
      })
      .collect()
  }

  /// Diagonal Green's function `G_N(j, j)` at one-based slice `j`.
  fn green(&self, j: u8) -> f64 {
    let theta = self.theta();
    let j = f64::from(j);
    (j * theta).sinh() * ((self.ends() - j) * theta).sinh()
      / ((theta.sinh() / self.step()) * (self.ends() * theta).sinh())
  }

  /// Mehler prefactor ratio `D_N / D_∞`.
  pub(crate) fn prefactor_ratio(&self) -> f64 {
    let (a, theta) = (self.step(), self.theta());
    let discrete = (theta.sinh() / (2.0 * PI * a * (self.ends() * theta).sinh())).sqrt();
    let continuum = (self.omega / (2.0 * PI * (self.omega * self.horizon).sinh())).sqrt();
    discrete / continuum
  }

  /// Trapezoidal action `S_N(φ; x_a, x_b)` of the interior values `interior`.
  pub(crate) fn action(&self, interior: &[f64]) -> f64 {
    let a = self.step();
    let path: Vec<f64> = core::iter::once(self.start)
      .chain(interior.iter().copied())
      .chain(core::iter::once(self.end))
      .collect();
    path
      .iter()
      .zip(path.iter().skip(1))
      .map(|(&left, &right)| {
        (0.25 * a * self.omega * self.omega).mul_add(
          left.mul_add(left, right * right),
          0.5 * (right - left).powi(2) / a,
        )
      })
      .sum()
  }

  /// Exact discrete midpoint observable `⟨φ(T/2)²⟩_N` (central-pair average for even `N`).
  pub(crate) fn discrete_observable(&self) -> f64 {
    let classical = self.classical_path();
    let at = |j: u8| {
      let value = classical
        .get(usize::from(j - 1))
        .copied()
        .unwrap_or_default();
      value.mul_add(value, self.green(j))
    };
    if self.slices % 2 == 1 {
      at(self.slices / 2 + 1)
    } else {
      f64::midpoint(at(self.slices / 2), at(self.slices / 2 + 1))
    }
  }

  /// Exact continuum midpoint observable `⟨φ(T/2)²⟩_∞`.
  pub(crate) fn continuum_observable(&self) -> f64 {
    let wt = self.omega * self.horizon;
    let mid = (self.start + self.end) * (wt / 2.0).sinh() / wt.sinh();
    mid.mul_add(mid, (wt / 2.0).sinh().powi(2) / (self.omega * wt.sinh()))
  }
}

#[cfg(test)]
mod tests;
