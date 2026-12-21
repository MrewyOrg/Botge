//! Deterministic base and overlay pools sliced to the register budget of Proposition 4.1.

use std::collections::HashSet;

use botge_domain::emotes::Emote;

use crate::{Budget, BudgetError, QuadBudget};

/// Base and overlay emotes the 4-party Spectral GHZ circuit can address.
#[derive(Clone, Debug)]
pub struct QuadPools<'a> {
  base: Vec<&'a Emote>,
  overlay: Vec<&'a Emote>,
  budget: QuadBudget,
}

impl<'a> QuadPools<'a> {
  /// Splits a catalog into sorted base and overlay pools and slices their quad-capped prefixes.
  ///
  /// # Errors
  ///
  /// Returns a [`BudgetError`] when fewer than two base or two overlay emotes remain.
  pub fn new(emotes: impl IntoIterator<Item = &'a Emote>) -> Result<Self, BudgetError> {
    let (mut base, mut overlay) = partition_catalog(emotes);
    let budget = QuadBudget::new(base.len(), overlay.len())?;
    sort_and_truncate(&mut base, budget.base_pool());
    sort_and_truncate(&mut overlay, budget.overlay_pool());
    Ok(Self {
      base,
      overlay,
      budget,
    })
  }

  /// The quad register budget the pools were sliced to.
  #[must_use]
  pub const fn budget(&self) -> QuadBudget {
    self.budget
  }

  /// The `M_b` base emotes in index order.
  #[must_use]
  pub fn base(&self) -> &[&'a Emote] {
    &self.base
  }

  /// The `M_o` overlay emotes in index order.
  #[must_use]
  pub fn overlay(&self) -> &[&'a Emote] {
    &self.overlay
  }
}

fn partition_catalog<'a>(
  emotes: impl IntoIterator<Item = &'a Emote>,
) -> (Vec<&'a Emote>, Vec<&'a Emote>) {
  let emotes = emotes.into_iter();
  let mut seen = HashSet::with_capacity(emotes.size_hint().0);
  emotes
    .filter(|emote| {
      emote
        .name
        .chars()
        .any(|character| character != '`' && !character.is_whitespace())
        && seen.insert(emote.id.as_str())
    })
    .partition(|emote| !emote.overlaying)
}

fn sort_and_truncate(pool: &mut Vec<&Emote>, size: u32) {
  pool.sort_by(|&left, &right| {
    (identifier_hash(&left.id), left.id.as_str())
      .cmp(&(identifier_hash(&right.id), right.id.as_str()))
  });
  pool.truncate(usize::try_from(size).unwrap_or(usize::MAX));
}

/// Base and overlay emotes the circuit can address, each sorted and capped by its [`Budget`].
///
/// The order is a fixed 64-bit FNV-1a hash of each identifier, with ties broken by the identifier
/// (`def:order`). Display names do not enter the key.
#[derive(Clone, Debug)]
pub struct Pools<'a> {
  base: Vec<&'a Emote>,
  overlay: Vec<&'a Emote>,
  budget: Budget,
}

impl<'a> Pools<'a> {
  /// Splits a catalog into sorted base and overlay pools and slices their capped prefixes.
  ///
  /// Entries whose name is blank or only backticks, which a caption cannot show, are skipped
  /// first. A repeated provider ID then keeps its first remaining entry, so guild additions listed
  /// first keep their names.
  ///
  /// # Errors
  ///
  /// Returns a [`BudgetError`] when fewer than two base or two overlay emotes remain.
  pub fn new(emotes: impl IntoIterator<Item = &'a Emote>) -> Result<Self, BudgetError> {
    let (mut base, mut overlay) = partition_catalog(emotes);
    let budget = Budget::new(base.len(), overlay.len())?;
    sort_and_truncate(&mut base, budget.base_pool());
    sort_and_truncate(&mut overlay, budget.overlay_pool());
    Ok(Self {
      base,
      overlay,
      budget,
    })
  }

  /// The register budget the pools were sliced to.
  #[must_use]
  pub const fn budget(&self) -> Budget {
    self.budget
  }

  /// The `M_b` base emotes in index order.
  #[must_use]
  pub fn base(&self) -> &[&'a Emote] {
    &self.base
  }

  /// The `M_o` overlay emotes in index order.
  #[must_use]
  pub fn overlay(&self) -> &[&'a Emote] {
    &self.overlay
  }
}

/// FNV-1a 64-bit hash of an identifier. The offset basis and prime are the standard constants.
fn identifier_hash(identifier: &str) -> u64 {
  let mut hash = 0xcbf2_9ce4_8422_2325_u64;
  for byte in identifier.as_bytes() {
    hash ^= u64::from(*byte);
    hash = hash.wrapping_mul(0x0100_0000_01b3);
  }
  hash
}

#[cfg(test)]
mod tests;
