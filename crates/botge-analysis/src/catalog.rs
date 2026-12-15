//! Deterministic non-overlay emote pool ordered by lowercased name, then ID, that always holds
//! both worldline endpoints.

use core::{error::Error, fmt};
use std::collections::HashSet;

use botge_domain::emotes::Emote;

/// Minimum non-overlay emotes required for path endpoints.
pub const MIN_POOL_SIZE: usize = 2;

/// Maximum non-overlay emotes included in one path-integral catalog slice.
pub const MAX_POOL_SIZE: usize = 1024;

/// Deterministic catalog pool of deduplicated non-overlay emotes (`2..=1024`) holding both
/// endpoints.
///
/// The field grid follows the pool order, so neighbouring grid points are alphabetical
/// neighbours and a worldline visibly walks the alphabet between its endpoints.
#[derive(Clone, Debug)]
pub struct Pool<'a> {
  emotes: Vec<&'a Emote>,
  start: (u16, &'a Emote),
  end: (u16, &'a Emote),
}

impl<'a> Pool<'a> {
  /// Filters to non-overlay emotes with readable names, deduplicates by ID, and sorts by
  /// `(lowercase name, id)`.
  ///
  /// Catalogs above [`MAX_POOL_SIZE`] keep a slice that always holds `start` and `end`: the
  /// contiguous [`MAX_POOL_SIZE`]-wide window centred on the endpoints when they are at most that
  /// far apart, and otherwise both endpoints plus evenly strided emotes between them.
  ///
  /// # Errors
  ///
  /// Returns [`PoolError::TooFew`] when fewer than two distinct non-overlay emotes remain, and
  /// [`PoolError::EndpointNotEligible`] when `start` or `end` is an overlay, unnamed, or absent.
  pub fn new(
    emotes: impl IntoIterator<Item = &'a Emote>,
    start: &Emote,
    end: &Emote,
  ) -> Result<Self, PoolError> {
    let sorted = sorted(emotes)?;
    let position = |target: &Emote| {
      if is_eligible(target) {
        sorted.iter().position(|emote| emote.id == target.id)
      } else {
        None
      }
    };
    let (Some(start_at), Some(end_at)) = (position(start), position(end)) else {
      return Err(PoolError::EndpointNotEligible);
    };
    let emotes = select(&sorted, start_at.min(end_at), start_at.max(end_at));
    let index = |target: &Emote| {
      emotes
        .iter()
        .position(|emote| emote.id == target.id)
        .and_then(|at| Some((u16::try_from(at).ok()?, *emotes.get(at)?)))
        .ok_or(PoolError::EndpointNotEligible)
    };
    let (start, end) = (index(start)?, index(end)?);
    Ok(Self { emotes, start, end })
  }

  /// Spans the whole name-ordered catalog from its first to its last eligible emote.
  ///
  /// Catalogs above [`MAX_POOL_SIZE`] keep the first and last emotes plus evenly strided emotes
  /// between them, so the pool samples every part of the alphabet.
  ///
  /// # Errors
  ///
  /// Returns [`PoolError::TooFew`] when fewer than two distinct non-overlay emotes remain.
  pub fn spanning(emotes: impl IntoIterator<Item = &'a Emote>) -> Result<Self, PoolError> {
    let sorted = sorted(emotes)?;
    let emotes = select(&sorted, 0, sorted.len() - 1);
    // `sorted` holds at least two emotes, so `select` keeps a first and a last one.
    let (first, last) = emotes
      .first()
      .copied()
      .zip(emotes.last().copied())
      .ok_or(PoolError::TooFew { found: 0 })?;
    let last_index = u16::try_from(emotes.len() - 1).unwrap_or(u16::MAX);
    Ok(Self {
      emotes,
      start: (0, first),
      end: (last_index, last),
    })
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

  /// Borrowed catalog slice in canonical `(lowercase name, id)` index order.
  #[must_use]
  pub fn emotes(&self) -> &[&'a Emote] {
    &self.emotes
  }

  /// Zero-based pool index of the start endpoint.
  #[must_use]
  pub const fn start_index(&self) -> u16 {
    self.start.0
  }

  /// Zero-based pool index of the end endpoint.
  #[must_use]
  pub const fn end_index(&self) -> u16 {
    self.end.0
  }

  /// Start endpoint emote.
  #[must_use]
  pub const fn start(&self) -> &'a Emote {
    self.start.1
  }

  /// End endpoint emote.
  #[must_use]
  pub const fn end(&self) -> &'a Emote {
    self.end.1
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

fn is_eligible(emote: &Emote) -> bool {
  !emote.overlaying
    && emote
      .name
      .chars()
      .any(|ch| ch != '`' && !ch.is_whitespace())
}

/// Picks at most [`MAX_POOL_SIZE`] sorted emotes holding positions `low <= high`.
/// Keeps eligible emotes once by ID and sorts them by `(lowercase name, id)`.
///
/// # Errors
///
/// Returns [`PoolError::TooFew`] when fewer than [`MIN_POOL_SIZE`] emotes remain.
fn sorted<'a>(emotes: impl IntoIterator<Item = &'a Emote>) -> Result<Vec<&'a Emote>, PoolError> {
  let iter = emotes.into_iter();
  let mut seen = HashSet::with_capacity(iter.size_hint().0);
  let mut sorted: Vec<&'a Emote> = iter
    .filter(|emote| is_eligible(emote) && seen.insert(emote.id.as_str()))
    .collect();
  if sorted.len() < MIN_POOL_SIZE {
    return Err(PoolError::TooFew {
      found: sorted.len(),
    });
  }
  sorted.sort_by_cached_key(|&emote: &&'a Emote| (emote.name.to_lowercase(), emote.id.as_str()));
  Ok(sorted)
}

fn select<'a>(sorted: &[&'a Emote], low: usize, high: usize) -> Vec<&'a Emote> {
  let total = sorted.len();
  if total <= MAX_POOL_SIZE {
    return sorted.to_vec();
  }
  if high - low < MAX_POOL_SIZE {
    let first = window_start(total, low, high);
    return sorted
      .get(first..first + MAX_POOL_SIZE)
      .unwrap_or_default()
      .to_vec();
  }
  (0..MAX_POOL_SIZE)
    .filter_map(|step| sorted.get(stride_position(low, high, step)).copied())
    .collect()
}

/// First position of the [`MAX_POOL_SIZE`]-wide window centred on `low..=high` within `total`.
fn window_start(total: usize, low: usize, high: usize) -> usize {
  let padding = (MAX_POOL_SIZE - (high - low + 1)) / 2;
  low.saturating_sub(padding).min(total - MAX_POOL_SIZE)
}

/// `step`-th of [`MAX_POOL_SIZE`] evenly strided positions from `low` to `high` inclusive.
const fn stride_position(low: usize, high: usize, step: usize) -> usize {
  low + step * (high - low) / (MAX_POOL_SIZE - 1)
}

/// Errors building a [`Pool`] around the endpoint emotes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PoolError {
  /// Fewer than two non-overlay catalog emotes were available.
  TooFew {
    /// Count found after filtering overlays and blanks.
    found: usize,
  },
  /// Chosen start or end emote is an overlay or not an enabled catalog emote.
  EndpointNotEligible,
}

impl fmt::Display for PoolError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::TooFew { found } => write!(
        f,
        "at least {MIN_POOL_SIZE} non-overlay emotes are required (found {found})"
      ),
      Self::EndpointNotEligible => {
        f.write_str("both start and end emotes must be enabled non-overlay emotes")
      }
    }
  }
}

impl Error for PoolError {}

#[cfg(test)]
mod tests;
