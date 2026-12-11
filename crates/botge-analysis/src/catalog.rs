//! Deterministic non-overlay emote pool ordered by `(fnv1a64(id), id)`.

use core::{error::Error, fmt};
use std::collections::HashSet;

use botge_domain::emotes::Emote;

/// Minimum non-overlay emotes required for path endpoints.
pub const MIN_POOL_SIZE: usize = 2;

/// Maximum non-overlay emotes included in one path-integral catalog slice.
pub const MAX_POOL_SIZE: usize = 1024;

const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

/// Computes the canonical 64-bit FNV-1a hash of `bytes`.
#[must_use]
pub fn fnv1a64(bytes: &[u8]) -> u64 {
  let mut hash = FNV_OFFSET_BASIS;
  for &byte in bytes {
    hash ^= u64::from(byte);
    hash = hash.wrapping_mul(FNV_PRIME);
  }
  hash
}

/// Deterministic catalog pool of deduplicated non-overlay emotes (`2..=1024`).
#[derive(Clone, Debug)]
pub struct Pool<'a> {
  emotes: Vec<&'a Emote>,
}

impl<'a> Pool<'a> {
  /// Filters to non-overlay emotes with readable names, deduplicates by ID, sorts by
  /// `(fnv1a64(id), id)`, and caps to [`MAX_POOL_SIZE`].
  ///
  /// # Errors
  ///
  /// Returns [`PoolError::TooFew`] when fewer than two distinct non-overlay emotes remain.
  pub fn new(emotes: impl IntoIterator<Item = &'a Emote>) -> Result<Self, PoolError> {
    let iter = emotes.into_iter();
    let mut seen = HashSet::with_capacity(iter.size_hint().0);
    let mut pool: Vec<&'a Emote> = iter
      .filter(|emote| {
        !emote.overlaying
          && emote
            .name
            .chars()
            .any(|ch| ch != '`' && !ch.is_whitespace())
          && seen.insert(emote.id.as_str())
      })
      .collect();
    pool.sort_by_cached_key(|&emote: &&'a Emote| (fnv1a64(emote.id.as_bytes()), emote.id.as_str()));
    pool.truncate(MAX_POOL_SIZE);
    if pool.len() < MIN_POOL_SIZE {
      return Err(PoolError::TooFew { found: pool.len() });
    }
    Ok(Self { emotes: pool })
  }

  /// Number of emotes in this pool (`2..=1024`).
  #[must_use]
  pub fn len(&self) -> u16 {
    u16::try_from(self.emotes.len()).unwrap_or(1024)
  }

  /// Always returns `false` because validated pools hold at least two emotes.
  #[must_use]
  pub const fn is_empty(&self) -> bool {
    self.emotes.is_empty()
  }

  /// Borrowed catalog slice in canonical `(fnv1a64(id), id)` index order.
  #[must_use]
  pub fn emotes(&self) -> &[&'a Emote] {
    &self.emotes
  }

  /// Returns the zero-based pool index of `emote`, if it belongs to this pool.
  #[must_use]
  pub fn index_of(&self, emote: &Emote) -> Option<u16> {
    self
      .emotes
      .iter()
      .position(|candidate| candidate.id == emote.id)
      .and_then(|pos| u16::try_from(pos).ok())
  }

  /// Returns the emote at `index`, if within bounds.
  #[must_use]
  pub fn get(&self, index: usize) -> Option<&'a Emote> {
    self.emotes.get(index).copied()
  }
}

/// Errors building a [`Pool`] or resolving endpoint emotes inside it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PoolError {
  /// Fewer than two non-overlay catalog emotes were available.
  TooFew {
    /// Count found after filtering overlays and blanks.
    found: usize,
  },
  /// Chosen start or end emote is an overlay or outside the pool slice.
  EndpointNotEligible,
}

impl fmt::Display for PoolError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::TooFew { found } => write!(
        f,
        "at least {MIN_POOL_SIZE} non-overlay emotes are required (found {found})"
      ),
      Self::EndpointNotEligible => f.write_str(
        "both start and end emotes must be enabled non-overlay base emotes in the first 1024 entries",
      ),
    }
  }
}

impl Error for PoolError {}

#[cfg(test)]
mod tests {
  #![expect(
    clippy::missing_errors_doc,
    clippy::missing_panics_doc,
    reason = "Fixture errors and assertion panics describe test failures"
  )]

  use std::collections::BTreeMap;

  use anyhow::Context as _;
  use botge_domain::emotes::Source;

  use super::*;

  fn sample_emote(id: &str, name: &str, overlaying: bool) -> Emote {
    Emote {
      id: id.into(),
      name: name.into(),
      source: Source::SevenTv,
      image: format!("https://cdn.7tv.app/emote/{id}/2x.webp"),
      sizes: BTreeMap::new(),
      animated: false,
      overlaying,
      tags: Vec::new(),
      added: false,
    }
  }

  #[test]
  fn filters_dedups_and_sorts_by_fnv1a() -> anyhow::Result<()> {
    let overlay = sample_emote("id_overlay", "Overlay", true);
    let emotes = [
      overlay.clone(),
      sample_emote("id_blank", "  `` ", false),
      sample_emote("b_id", "Bravo", false),
      sample_emote("a_id", "Alpha", false),
      sample_emote("a_id", "AlphaDup", false),
    ];
    let pool = Pool::new(&emotes)?;
    assert_eq!(pool.len(), 2);
    let ids: Vec<_> = pool.emotes().iter().map(|e| e.id.as_str()).collect();
    let expected_first = if fnv1a64(b"a_id") <= fnv1a64(b"b_id") {
      "a_id"
    } else {
      "b_id"
    };
    assert_eq!(ids.first().copied(), Some(expected_first));
    assert!(pool.index_of(&overlay).is_none());
    let first = pool.get(0).context("first pool emote")?;
    assert_eq!(first.id, expected_first);
    Ok(())
  }

  #[test]
  fn rejects_fewer_than_two_non_overlay_emotes() -> anyhow::Result<()> {
    let only_one = [
      sample_emote("only", "One", false),
      sample_emote("ov", "Overlay", true),
    ];
    let err = Pool::new(&only_one)
      .err()
      .context("expected TooFew error")?;
    assert_eq!(err, PoolError::TooFew { found: 1 });
    Ok(())
  }
}
