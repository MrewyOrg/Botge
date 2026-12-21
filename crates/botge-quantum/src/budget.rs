//! Register sizing for the quantum emote circuit (Proposition 4.1).

use core::{error::Error, fmt};

/// Smallest pool the circuit samples from; a single emote leaves nothing to entangle.
pub(crate) const MIN_POOL: usize = 2;

/// Widest base register: a 1024-emote pool needs ten qubits.
const MAX_BASE_BITS: u32 = 10;

/// Widest overlay register: a 128-emote pool needs seven qubits.
const MAX_OVERLAY_BITS: u32 = 7;

/// Qubits the circuit may use in total.
const QUBIT_BUDGET: u32 = 16;

/// Widest base register in the 4-party Spectral GHZ circuit (`M_b <= 32`).
const MAX_QUAD_BASE_BITS: u32 = 5;

/// Half-register qubit budget for the 4-party Spectral GHZ circuit (`2 * (n_b + n_o) <= 16`).
const QUAD_HALF_BUDGET: u32 = 8;

/// Register budget for one 4-party Spectral GHZ request (`EntangleQuad`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuadBudget {
  base_pool: u32,
  overlay_pool: u32,
  base_bits: u32,
  overlay_bits: u32,
}

impl QuadBudget {
  /// Caps both pools and sizes the paired registers so `2 * (n_b + n_o) <= 16`.
  ///
  /// # Errors
  ///
  /// Returns [`BudgetError::BasePoolTooSmall`] or [`BudgetError::OverlayPoolTooSmall`] when a pool
  /// holds fewer than two emotes.
  pub fn new(base_count: usize, overlay_count: usize) -> Result<Self, BudgetError> {
    if base_count < MIN_POOL {
      return Err(BudgetError::BasePoolTooSmall { count: base_count });
    }
    if overlay_count < MIN_POOL {
      return Err(BudgetError::OverlayPoolTooSmall {
        count: overlay_count,
      });
    }
    let base_pool = capped(base_count, MAX_QUAD_BASE_BITS);
    let overlay_pool = capped(
      overlay_count,
      MAX_OVERLAY_BITS.min(QUAD_HALF_BUDGET - bits(base_pool)),
    );
    Ok(Self {
      base_pool,
      overlay_pool,
      base_bits: bits(base_pool),
      overlay_bits: bits(overlay_pool),
    })
  }

  /// Number of base emotes per base register, `M_b`.
  #[must_use]
  pub const fn base_pool(self) -> u32 {
    self.base_pool
  }

  /// Number of overlay emotes per overlay register, `M_o`.
  #[must_use]
  pub const fn overlay_pool(self) -> u32 {
    self.overlay_pool
  }

  /// Base register width `n_b = ⌈log₂ M_b⌉`, between 1 and 5.
  #[must_use]
  pub const fn base_bits(self) -> u32 {
    self.base_bits
  }

  /// Overlay register width `n_o = ⌈log₂ M_o⌉`, between 1 and 7.
  #[must_use]
  pub const fn overlay_bits(self) -> u32 {
    self.overlay_bits
  }

  /// Total 4-party circuit width `2 * (n_b + n_o)`, at most 16.
  #[must_use]
  pub const fn qubits(self) -> u32 {
    2 * (self.base_bits + self.overlay_bits)
  }
}

/// Register budget for one quantum emote request.
///
/// The base pool takes up to ten qubits and the overlay pool up to seven of the remaining budget,
/// `M_b = min(C_b, 2^10)` and `M_o = min(C_o, 2^min(7, 16 - n_b))`. Each register uses
/// `n = ⌈log₂ M⌉` qubits and is more than half occupied (`N / 2 < M ≤ N`), so the circuit uses at
/// most sixteen qubits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Budget {
  base_pool: u32,
  overlay_pool: u32,
  base_bits: u32,
  overlay_bits: u32,
}

impl Budget {
  /// Caps both pools and sizes their registers.
  ///
  /// # Errors
  ///
  /// Returns [`BudgetError::BasePoolTooSmall`] or [`BudgetError::OverlayPoolTooSmall`] when a pool
  /// holds fewer than two emotes.
  pub fn new(base_count: usize, overlay_count: usize) -> Result<Self, BudgetError> {
    if base_count < MIN_POOL {
      return Err(BudgetError::BasePoolTooSmall { count: base_count });
    }
    if overlay_count < MIN_POOL {
      return Err(BudgetError::OverlayPoolTooSmall {
        count: overlay_count,
      });
    }
    let base_pool = capped(base_count, MAX_BASE_BITS);
    let overlay_pool = capped(
      overlay_count,
      MAX_OVERLAY_BITS.min(QUBIT_BUDGET - bits(base_pool)),
    );
    Ok(Self {
      base_pool,
      overlay_pool,
      base_bits: bits(base_pool),
      overlay_bits: bits(overlay_pool),
    })
  }

  /// Number of base emotes the circuit samples from, `M_b`.
  #[must_use]
  pub const fn base_pool(self) -> u32 {
    self.base_pool
  }

  /// Number of overlay emotes the circuit samples from, `M_o`.
  #[must_use]
  pub const fn overlay_pool(self) -> u32 {
    self.overlay_pool
  }

  /// Base register width `n_b = ⌈log₂ M_b⌉`, between 1 and 10.
  #[must_use]
  pub const fn base_bits(self) -> u32 {
    self.base_bits
  }

  /// Overlay register width `n_o = ⌈log₂ M_o⌉`, between 1 and 7.
  #[must_use]
  pub const fn overlay_bits(self) -> u32 {
    self.overlay_bits
  }

  /// Total circuit width `n_b + n_o`, at most 16.
  #[must_use]
  pub const fn qubits(self) -> u32 {
    self.base_bits + self.overlay_bits
  }
}

/// Caps `count` at `2^cap_bits` emotes; every cap fits in `u32`.
fn capped(count: usize, cap_bits: u32) -> u32 {
  u32::try_from(count.min(1 << cap_bits)).unwrap_or(u32::MAX)
}

/// Register width `⌈log₂ pool⌉` for a pool of at least two emotes.
const fn bits(pool: u32) -> u32 {
  pool.next_power_of_two().trailing_zeros()
}

/// Why a quantum emote request cannot form a register budget.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BudgetError {
  /// The base pool holds fewer than two emotes.
  BasePoolTooSmall {
    /// Number of base emotes available.
    count: usize,
  },
  /// The overlay pool holds fewer than two emotes.
  OverlayPoolTooSmall {
    /// Number of overlay emotes available.
    count: usize,
  },
}

impl fmt::Display for BudgetError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let (pool, count) = match *self {
      Self::BasePoolTooSmall { count } => ("base", count),
      Self::OverlayPoolTooSmall { count } => ("overlay", count),
    };
    write!(
      f,
      "the {pool} pool needs at least {MIN_POOL} emotes, found {count}"
    )
  }
}

impl Error for BudgetError {}

#[cfg(test)]
mod tests;
