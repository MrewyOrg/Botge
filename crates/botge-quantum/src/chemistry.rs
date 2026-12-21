//! 5-qubit Grover mask planning and 4-site Trotterized Hückel verification for `/react-emote`.

use crate::{GroverMaskRequest, GroverMaskSample, Huckel4Request, Huckel4Sample, QuantumError};

/// Qubit count of the 5-qubit Grover compatibility-mask search.
pub const GROVER_QUBITS: u32 = 5;
/// Qubit count of the 4-site Trotterized Hückel circuit.
pub const HUCKEL_QUBITS: u32 = 4;
/// Minimum shot count for `/v1/huckel4`.
pub const HUCKEL_MIN_SHOTS: u16 = 16;
/// Maximum shot count for `/v1/huckel4`.
pub const HUCKEL_MAX_SHOTS: u16 = 512;
/// Default shot count for `/v1/huckel4`.
pub const HUCKEL_DEFAULT_SHOTS: u16 = 256;
/// Maximum first-order Trotter steps for `/v1/huckel4`.
pub const HUCKEL_MAX_TROTTER_STEPS: u8 = 4;

/// Optimal 5-qubit Grover iteration count for `count` marked items (`1..=32`).
#[must_use]
pub const fn grover_iterations(count: u32) -> u8 {
  match count {
    1 => 4,
    2 => 3,
    3 | 4 => 2,
    5..=13 => 1,
    _ => 0,
  }
}

/// Plans and validates one 5-qubit Grover search over a non-empty 32-bit compatibility mask.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GroverMaskPlan {
  mask: u32,
  iterations: u8,
}

impl GroverMaskPlan {
  /// Builds a plan for `mask`, rejecting the empty mask.
  ///
  /// # Errors
  ///
  /// Returns [`QuantumError::Invalid`] when `mask == 0`.
  pub const fn new(mask: u32) -> Result<Self, QuantumError> {
    if mask == 0 {
      return Err(QuantumError::Invalid);
    }
    Ok(Self {
      mask,
      iterations: grover_iterations(mask.count_ones()),
    })
  }

  /// Wire request for `POST /v1/grover-mask`.
  #[must_use]
  pub const fn request(self) -> GroverMaskRequest {
    GroverMaskRequest { mask: self.mask }
  }

  /// Verifies that `sample` matches the width, iteration count, and marked bitmask.
  ///
  /// # Errors
  ///
  /// Returns [`QuantumError::Invalid`] when any field disagrees with this plan.
  pub const fn resolve(self, sample: GroverMaskSample) -> Result<u8, QuantumError> {
    if sample.qubits != GROVER_QUBITS
      || sample.iterations != self.iterations
      || sample.index >= 32
      || (self.mask & (1_u32 << sample.index)) == 0
    {
      return Err(QuantumError::Invalid);
    }
    Ok(sample.index)
  }
}

/// Plans and validates one 4-site half-filled Trotterized Hückel measurement.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Huckel4Plan {
  alphas: [f64; 4],
  betas: [f64; 3],
  dt: f64,
  trotter_steps: u8,
  shots: u16,
}

impl Huckel4Plan {
  /// Validates Hückel parameters and builds a request plan.
  ///
  /// # Errors
  ///
  /// Returns [`QuantumError::Invalid`] when any parameter is non-finite or out of range.
  pub fn new(
    alphas: [f64; 4],
    betas: [f64; 3],
    dt: f64,
    trotter_steps: u8,
    shots: u16,
  ) -> Result<Self, QuantumError> {
    if alphas
      .iter()
      .chain(betas.iter())
      .any(|v| !v.is_finite() || v.abs() > 4.0)
      || !dt.is_finite()
      || dt <= 0.0
      || dt > 1.0
      || !(1..=HUCKEL_MAX_TROTTER_STEPS).contains(&trotter_steps)
      || !(HUCKEL_MIN_SHOTS..=HUCKEL_MAX_SHOTS).contains(&shots)
    {
      return Err(QuantumError::Invalid);
    }
    Ok(Self {
      alphas,
      betas,
      dt,
      trotter_steps,
      shots,
    })
  }

  /// Wire request for `POST /v1/huckel4`.
  #[must_use]
  pub const fn request(self) -> Huckel4Request {
    Huckel4Request {
      alphas: self.alphas,
      betas: self.betas,
      dt: self.dt,
      trotter_steps: self.trotter_steps,
      shots: self.shots,
    }
  }

  /// Verifies the returned site densities conserve 2 π electrons within floating-point tolerance.
  ///
  /// # Errors
  ///
  /// Returns [`QuantumError::Invalid`] on mismatched metadata or conservation violations.
  pub fn resolve(self, sample: Huckel4Sample) -> Result<[f64; 4], QuantumError> {
    let sum: f64 = sample.site_densities.iter().sum();
    if sample.qubits != HUCKEL_QUBITS
      || sample.trotter_steps != self.trotter_steps
      || sample.shots != self.shots
      || sample
        .site_densities
        .iter()
        .any(|d| !d.is_finite() || *d < 0.0 || *d > 1.0)
      || !sample.total_electrons.is_finite()
      || (sum - 2.0).abs() > 1e-6
      || (sample.total_electrons - 2.0).abs() > 1e-6
    {
      return Err(QuantumError::Invalid);
    }
    Ok(sample.site_densities)
  }
}

#[cfg(test)]
mod tests;
