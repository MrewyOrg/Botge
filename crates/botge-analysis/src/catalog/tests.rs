//! Exercises non-overlay emote pool filtering, deterministic ordering, and error formatting.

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
  let alpha = sample_emote("a_id", "Alpha", false);
  let emotes = [
    overlay.clone(),
    sample_emote("id_blank", "  `` ", false),
    sample_emote("b_id", "Bravo", false),
    alpha.clone(),
    sample_emote("a_id", "AlphaDup", false),
  ];
  let pool = Pool::new(&emotes)?;
  assert!(!pool.is_empty());
  assert_eq!(pool.len(), 2);
  let ids: Vec<_> = pool.emotes().iter().map(|e| e.id.as_str()).collect();
  let expected_first = if fnv1a64(b"a_id") <= fnv1a64(b"b_id") {
    "a_id"
  } else {
    "b_id"
  };
  assert_eq!(ids.first().copied(), Some(expected_first));
  assert!(pool.index_of(&alpha).is_some());
  assert!(pool.index_of(&overlay).is_none());
  let first = pool.get(0).context("first pool emote")?;
  assert_eq!(first.id, expected_first);
  assert!(pool.get(99).is_none());
  Ok(())
}

#[test]
fn rejects_fewer_than_two_non_overlay_emotes_and_formats_errors() -> anyhow::Result<()> {
  let only_one = [
    sample_emote("only", "One", false),
    sample_emote("ov", "Overlay", true),
  ];
  let err = Pool::new(&only_one)
    .err()
    .context("expected TooFew error")?;
  assert_eq!(err, PoolError::TooFew { found: 1 });
  assert_eq!(
    err.to_string(),
    "at least 2 non-overlay emotes are required (found 1)"
  );
  assert_eq!(
    PoolError::EndpointNotEligible.to_string(),
    "both start and end emotes must be enabled non-overlay base emotes in the first 1024 entries"
  );
  Ok(())
}
