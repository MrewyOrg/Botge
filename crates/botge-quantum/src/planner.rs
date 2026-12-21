//! Maps sliced pools to a sidecar request and checks the measured indices against them.

use botge_domain::emotes::Emote;

use crate::{EntangleRequest, Pools, QuantumError, Sample, Steps};

/// One `/quantum-emote` request: the sliced pools and the coupling level.
#[derive(Clone, Debug)]
pub struct Plan<'a> {
  pools: Pools<'a>,
  steps: Steps,
}

impl<'a> Plan<'a> {
  /// Pairs the pools with the requested number of coupling steps.
  #[must_use]
  pub const fn new(pools: Pools<'a>, steps: Steps) -> Self {
    Self { pools, steps }
  }

  /// The sidecar request: `M_b`, `M_o` and `L`, whose widths fit sixteen qubits by construction.
  #[must_use]
  pub const fn request(&self) -> EntangleRequest {
    let budget = self.pools.budget();
    EntangleRequest {
      base_pool_size: budget.base_pool(),
      overlay_pool_size: budget.overlay_pool(),
      steps: self.steps,
    }
  }

  /// Maps a measured sample back to the emotes it addresses.
  ///
  /// # Errors
  ///
  /// Returns [`QuantumError::Invalid`] when the sample's circuit width differs from the budget or
  /// an index falls outside its pool; such a sample did not come from this request.
  pub fn resolve(&self, sample: &Sample) -> Result<Selection<'a>, QuantumError> {
    let index = |value: u32| usize::try_from(value).ok();
    let base = index(sample.base_index).and_then(|index| self.pools.base().get(index));
    let overlay = index(sample.overlay_index).and_then(|index| self.pools.overlay().get(index));
    match (base, overlay) {
      (Some(&base), Some(&overlay)) if sample.qubits == self.pools.budget().qubits() => {
        let budget = self.pools.budget();
        Ok(Selection {
          base,
          overlay,
          qubits: sample.qubits,
          steps: self.steps,
          base_index: sample.base_index,
          overlay_index: sample.overlay_index,
          base_bits: budget.base_bits(),
          overlay_bits: budget.overlay_bits(),
        })
      }
      _ => Err(QuantumError::Invalid),
    }
  }
}

/// The base and overlay emotes one accepted shot selected, with the circuit that measured them.
///
/// Its [`Display`](core::fmt::Display) form is the reply caption.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Selection<'a> {
  pub(crate) base: &'a Emote,
  pub(crate) overlay: &'a Emote,
  pub(crate) qubits: u32,
  pub(crate) steps: Steps,
  pub(crate) base_index: u32,
  pub(crate) overlay_index: u32,
  pub(crate) base_bits: u32,
  pub(crate) overlay_bits: u32,
}

impl<'a> Selection<'a> {
  /// The drawn base emote.
  #[must_use]
  pub const fn base(&self) -> &'a Emote {
    self.base
  }

  /// The drawn overlay emote, drawn over [`Self::base`].
  #[must_use]
  pub const fn overlay(&self) -> &'a Emote {
    self.overlay
  }

  /// Total qubits simulated for this draw.
  #[must_use]
  pub const fn qubits(&self) -> u32 {
    self.qubits
  }

  /// Coupling level `L` used to draw this pair.
  #[must_use]
  pub const fn steps(&self) -> Steps {
    self.steps
  }

  /// Normalized signed circular Fejér displacement in `[-1.0, 1.0]` relative to the wide slice.
  #[must_use]
  pub fn displacement(&self) -> f64 {
    pair_displacement(
      self.base_index,
      self.overlay_index,
      self.base_bits,
      self.overlay_bits,
    )
  }
}

/// Computes the Fejér signed cyclic displacement between the narrow register and wide high bits.
pub(crate) fn pair_displacement(
  base_index: u32,
  overlay_index: u32,
  base_bits: u32,
  overlay_bits: u32,
) -> f64 {
  let (wide, narrow, wide_bits, narrow_bits) = if base_bits >= overlay_bits {
    (base_index, overlay_index, base_bits, overlay_bits)
  } else {
    (overlay_index, base_index, overlay_bits, base_bits)
  };
  let slack = wide_bits - narrow_bits;
  crate::signed_cyclic_displacement(narrow, wide >> slack, 1 << narrow_bits)
}

#[cfg(test)]
mod tests;
