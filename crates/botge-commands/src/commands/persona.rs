//! Botge's reserved voice and randomized Discord-Markdown-safe kaomoji.

use std::{
  collections::hash_map::RandomState,
  hash::{BuildHasher as _, Hasher as _},
  sync::atomic::{AtomicU64, Ordering},
};

/// Calm, understated kaomoji for completed results.
pub(super) const CALM: [&str; 6] = [
  "( ᵕ ᵕ )",
  "( ˊ ᵕ ˋ )",
  "( ˙꒳\u{200b}˙ )",
  "( ˘-˘ )",
  "( ´･_･ˋ )",
  "(・_・)",
];

/// Quieter kaomoji for busy states, errors, and non-reactive replies.
pub(super) const SOFT: [&str; 4] = ["( ´･_･ˋ )", "(・_・)", "( ˘-˘ )", "( ˙-˙ )"];

static COUNTER: AtomicU64 = AtomicU64::new(0);

/// Picks one entry from `pool` using randomized `SipHash` state and a monotonic counter.
fn pick<const N: usize>(pool: &[&'static str; N]) -> &'static str {
  let mut hasher = RandomState::new().build_hasher();
  hasher.write_u64(COUNTER.fetch_add(1, Ordering::Relaxed));
  let bytes = hasher.finish().to_ne_bytes();
  let sample = u16::from_ne_bytes([bytes[0], bytes[1]]);
  #[expect(
    clippy::indexing_slicing,
    reason = "Every caller passes a non-empty const array, so `sample % N < N`."
  )]
  {
    pool[usize::from(sample) % N]
  }
}

/// Appends a randomized calm kaomoji to a single-line reply.
pub(super) fn calm(text: impl AsRef<str>) -> String {
  format!("{} {}", text.as_ref(), pick(&CALM))
}

/// Appends a randomized calm kaomoji to the end of the first line, leaving later metric lines clean.
pub(super) fn calm_first_line(text: &str) -> String {
  if let Some((head, rest)) = text.split_once('\n') {
    format!("{head} {}\n{rest}", pick(&CALM))
  } else {
    calm(text)
  }
}

/// Appends a randomized soft kaomoji to an error, busy, or non-reactive reply.
pub(super) fn soft(text: impl AsRef<str>) -> String {
  format!("{} {}", text.as_ref(), pick(&SOFT))
}

#[cfg(test)]
mod tests;
