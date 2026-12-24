//! Planning and verification for 4-party Spectral GHZ draws and GM-QAOA-1 schedule sampling.

use botge_domain::emotes::Emote;

use crate::{
  QaoaSample, QaoaScheduleRequest, QuadEntangleRequest, QuadPools, QuadSample, QuantumError, Steps,
  planner::pair_displacement,
};

/// Minimum number of legal pick schedules accepted by GM-QAOA-1.
pub const QAOA_MIN_SCHEDULES: usize = 2;

/// Maximum number of legal pick schedules accepted by GM-QAOA-1 (`4! = 24`).
pub const QAOA_MAX_SCHEDULES: usize = 24;

/// One 4-party Spectral GHZ request (`EntangleQuad`).
#[derive(Clone, Debug)]
pub struct QuadPlan<'a> {
  pools: QuadPools<'a>,
  steps: Steps,
}

impl<'a> QuadPlan<'a> {
  /// Pairs the quad-capped pools with the requested coupling level.
  #[must_use]
  pub const fn new(pools: QuadPools<'a>, steps: Steps) -> Self {
    Self { pools, steps }
  }

  /// Builds the strict JSON request for `POST /v1/entangle-quad`.
  #[must_use]
  pub const fn request(&self) -> QuadEntangleRequest {
    let budget = self.pools.budget();
    QuadEntangleRequest {
      base_pool_size: budget.base_pool(),
      overlay_pool_size: budget.overlay_pool(),
      steps: self.steps,
    }
  }

  /// Validates `sample` against the quad pools and returns the 4 mutually entangled emotes.
  ///
  /// # Errors
  ///
  /// Returns [`QuantumError::Invalid`] when the circuit width mismatches or any index is out of
  /// bounds.
  pub fn resolve(&self, sample: &QuadSample) -> Result<QuadSelection<'a>, QuantumError> {
    let budget = self.pools.budget();
    if sample.qubits != budget.qubits() {
      return Err(QuantumError::Invalid);
    }
    let idx = |value: u32| usize::try_from(value).ok();
    let base1 = idx(sample.base1_index).and_then(|i| self.pools.base().get(i));
    let overlay1 = idx(sample.overlay1_index).and_then(|i| self.pools.overlay().get(i));
    let base2 = idx(sample.base2_index).and_then(|i| self.pools.base().get(i));
    let overlay2 = idx(sample.overlay2_index).and_then(|i| self.pools.overlay().get(i));
    match (base1, overlay1, base2, overlay2) {
      (Some(&base1), Some(&overlay1), Some(&base2), Some(&overlay2)) => {
        let base_bits = budget.base_bits();
        let overlay_bits = budget.overlay_bits();
        let disp_pair1 = pair_displacement(
          sample.base1_index,
          sample.overlay1_index,
          base_bits,
          overlay_bits,
        );
        let disp_pair2 = pair_displacement(
          sample.base1_index,
          sample.overlay2_index,
          base_bits,
          overlay_bits,
        );
        let wide_bits = base_bits.max(overlay_bits);
        let disp_bases = if base_bits >= overlay_bits {
          signed_cyclic_displacement(sample.base2_index, sample.base1_index, 1 << wide_bits)
        } else {
          signed_cyclic_displacement(sample.overlay2_index, sample.overlay1_index, 1 << wide_bits)
        };
        Ok(QuadSelection {
          base1,
          overlay1,
          base2,
          overlay2,
          qubits: sample.qubits,
          steps: self.steps,
          disp_pair1,
          disp_pair2,
          disp_bases,
        })
      }
      _ => Err(QuantumError::Invalid),
    }
  }
}

/// Four mutually entangled emotes selected by one accepted `EntangleQuad` shot.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct QuadSelection<'a> {
  base1: &'a Emote,
  overlay1: &'a Emote,
  base2: &'a Emote,
  overlay2: &'a Emote,
  qubits: u32,
  steps: Steps,
  disp_pair1: f64,
  disp_pair2: f64,
  disp_bases: f64,
}

impl<'a> QuadSelection<'a> {
  /// First base emote.
  #[must_use]
  pub const fn base1(&self) -> &'a Emote {
    self.base1
  }

  /// First overlay emote.
  #[must_use]
  pub const fn overlay1(&self) -> &'a Emote {
    self.overlay1
  }

  /// Second base emote.
  #[must_use]
  pub const fn base2(&self) -> &'a Emote {
    self.base2
  }

  /// Second overlay emote.
  #[must_use]
  pub const fn overlay2(&self) -> &'a Emote {
    self.overlay2
  }

  /// All four emotes in `[base1, overlay1, base2, overlay2]` order.
  #[must_use]
  pub const fn emotes(&self) -> [&'a Emote; 4] {
    [self.base1, self.overlay1, self.base2, self.overlay2]
  }

  /// Total qubits simulated (`2 * (n_b + n_o)`).
  #[must_use]
  pub const fn qubits(&self) -> u32 {
    self.qubits
  }

  /// Coupling level `L`.
  #[must_use]
  pub const fn steps(&self) -> Steps {
    self.steps
  }

  /// Normalized signed circular Fejér displacement of pair 1 in `[-1.0, 1.0]`.
  #[must_use]
  pub const fn displacement_pair1(&self) -> f64 {
    self.disp_pair1
  }

  /// Normalized signed circular Fejér displacement of pair 2 in `[-1.0, 1.0]`.
  #[must_use]
  pub const fn displacement_pair2(&self) -> f64 {
    self.disp_pair2
  }

  /// Normalized signed circular Fejér displacement between the two wide registers in `[-1.0, 1.0]`.
  #[must_use]
  pub const fn displacement_bases(&self) -> f64 {
    self.disp_bases
  }
}

/// One GM-QAOA-1 pick-order optimization plan.
#[derive(Clone, Debug)]
pub struct QaoaPlan {
  costs: Vec<f64>,
  bits: u32,
  uniform_mean_cost: f64,
}

impl QaoaPlan {
  /// Validates `costs` (`2..=24`, finite, non-negative) and builds a plan.
  ///
  /// # Errors
  ///
  /// Returns [`QuantumError::Invalid`] when the count is outside `2..=24` or any cost is invalid.
  pub fn new(costs: Vec<f64>) -> Result<Self, QuantumError> {
    if !(QAOA_MIN_SCHEDULES..=QAOA_MAX_SCHEDULES).contains(&costs.len())
      || costs.iter().any(|cost| !cost.is_finite() || *cost < 0.0)
    {
      return Err(QuantumError::Invalid);
    }
    let bits = u32::try_from(costs.len())
      .map_err(|_error| QuantumError::Invalid)?
      .next_power_of_two()
      .trailing_zeros();
    let count = u32::try_from(costs.len()).map_err(|_error| QuantumError::Invalid)?;
    let uniform_mean_cost = costs.iter().sum::<f64>() / f64::from(count);
    Ok(Self {
      costs,
      bits,
      uniform_mean_cost,
    })
  }

  /// Builds the strict JSON request for `POST /v1/qaoa-schedule`.
  #[must_use]
  pub fn request(&self) -> QaoaScheduleRequest {
    QaoaScheduleRequest {
      costs: self.costs.clone(),
    }
  }

  /// Validates the sampled schedule index and returns its cost alongside the uniform mean.
  ///
  /// # Errors
  ///
  /// Returns [`QuantumError::Invalid`] when `qubits` mismatches or `schedule_index` is out of
  /// range.
  pub fn resolve(&self, sample: QaoaSample) -> Result<QaoaSelection, QuantumError> {
    let idx = usize::try_from(sample.schedule_index).map_err(|_error| QuantumError::Invalid)?;
    let &cost = self.costs.get(idx).ok_or(QuantumError::Invalid)?;
    if sample.qubits != self.bits {
      return Err(QuantumError::Invalid);
    }
    Ok(QaoaSelection {
      schedule_index: idx,
      qubits: sample.qubits,
      cost,
      uniform_mean_cost: self.uniform_mean_cost,
    })
  }
}

/// One validated GM-QAOA-1 schedule decision.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct QaoaSelection {
  schedule_index: usize,
  qubits: u32,
  cost: f64,
  uniform_mean_cost: f64,
}

impl QaoaSelection {
  /// Index into the submitted `costs` slice.
  #[must_use]
  pub const fn schedule_index(&self) -> usize {
    self.schedule_index
  }

  /// Qubits used by the GM-QAOA-1 circuit.
  #[must_use]
  pub const fn qubits(&self) -> u32 {
    self.qubits
  }

  /// Joint-space cost of the selected schedule.
  #[must_use]
  pub const fn cost(&self) -> f64 {
    self.cost
  }

  /// Uniform mean cost across all submitted schedules.
  #[must_use]
  pub const fn uniform_mean_cost(&self) -> f64 {
    self.uniform_mean_cost
  }
}

/// Wraps `(actual - reference) mod modulus` into `(-N/2, N/2]` and scales to `[-1.0, 1.0]`.
#[must_use]
pub fn signed_cyclic_displacement(actual: u32, reference: u32, modulus: u32) -> f64 {
  if modulus <= 1 {
    return 0.0;
  }
  let rem = (actual % modulus + modulus - reference % modulus) % modulus;
  let signed = if rem * 2 > modulus {
    i64::from(rem) - i64::from(modulus)
  } else {
    i64::from(rem)
  };
  let signed_f64 = f64::from(i32::try_from(signed).unwrap_or(0));
  (2.0 * signed_f64 / f64::from(modulus)).clamp(-1.0, 1.0)
}

#[cfg(test)]
mod tests;
