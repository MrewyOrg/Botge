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

fn named(count: usize) -> Vec<Emote> {
  (0..count)
    .map(|at| sample_emote(&format!("id{at:05}"), &format!("e{at:05}"), false))
    .collect()
}

fn at(emotes: &[Emote], index: usize) -> anyhow::Result<&Emote> {
  emotes.get(index).context("fixture emote")
}

fn ids(pool: &Pool<'_>) -> Vec<String> {
  pool.emotes().iter().map(|emote| emote.id.clone()).collect()
}

#[test]
fn filters_dedups_and_sorts_by_case_folded_name_then_id() -> anyhow::Result<()> {
  let overlay = sample_emote("id_overlay", "Overlay", true);
  let alpha = sample_emote("z_id", "alpha", false);
  let bravo = sample_emote("a_id", "Bravo", false);
  let emotes = [
    overlay.clone(),
    sample_emote("id_blank", "  `` ", false),
    bravo.clone(),
    alpha.clone(),
    sample_emote("z_id", "AlphaDup", false),
    sample_emote("b_id", "ALPHA", false),
  ];
  let pool = Pool::new(&emotes, &alpha, &bravo)?;
  assert!(!pool.is_empty());
  assert_eq!(pool.len(), 3);
  assert_eq!(ids(&pool), ["b_id", "z_id", "a_id"]);
  assert_eq!((pool.start_index(), pool.end_index()), (1, 2));
  assert_eq!(
    (pool.start().id.as_str(), pool.end().id.as_str()),
    ("z_id", "a_id")
  );
  assert_eq!(pool.index_of(&alpha), Some(1));
  assert!(pool.index_of(&overlay).is_none());
  let first = pool.get(0).context("first pool emote")?;
  assert_eq!(first.id, "b_id");
  assert!(pool.get(99).is_none());
  assert_eq!(
    Pool::new(&emotes, &overlay, &bravo).err(),
    Some(PoolError::EndpointNotEligible)
  );
  let stranger = sample_emote("missing", "Missing", false);
  assert_eq!(
    Pool::new(&emotes, &alpha, &stranger).err(),
    Some(PoolError::EndpointNotEligible)
  );
  Ok(())
}

#[test]
fn large_catalogs_keep_a_centred_window_around_close_endpoints() -> anyhow::Result<()> {
  let emotes = named(3000);
  let (start, end) = (at(&emotes, 1500)?, at(&emotes, 1600)?);
  let pool = Pool::new(&emotes, start, end)?;
  assert_eq!(usize::from(pool.len()), MAX_POOL_SIZE);
  // The 101 endpoint emotes leave 923 slots: 461 before and 462 after.
  assert_eq!(pool.get(0).context("first")?.id, "id01039");
  assert_eq!(pool.get(1023).context("last")?.id, "id02062");
  assert_eq!(pool.start().id, "id01500");
  assert_eq!(pool.end().id, "id01600");
  assert_eq!(pool.start_index(), 461);

  // Windows near either end shift inwards instead of running off the catalog.
  let low = Pool::new(&emotes, at(&emotes, 10)?, at(&emotes, 3)?)?;
  assert_eq!(low.get(0).context("first")?.id, "id00000");
  assert_eq!((low.start_index(), low.end_index()), (10, 3));
  let high = Pool::new(&emotes, at(&emotes, 2999)?, at(&emotes, 2990)?)?;
  assert_eq!(high.get(1023).context("last")?.id, "id02999");
  assert_eq!(high.start_index(), 1023);
  Ok(())
}

#[test]
fn large_catalogs_stride_between_distant_endpoints() -> anyhow::Result<()> {
  let emotes = named(5000);
  let pool = Pool::new(&emotes, at(&emotes, 4500)?, at(&emotes, 100)?)?;
  assert_eq!(usize::from(pool.len()), MAX_POOL_SIZE);
  assert_eq!(pool.get(0).context("first")?.id, "id00100");
  assert_eq!(pool.get(1023).context("last")?.id, "id04500");
  assert_eq!((pool.start_index(), pool.end_index()), (1023, 0));
  let order = ids(&pool);
  assert!(
    order
      .iter()
      .zip(order.iter().skip(1))
      .all(|(low, high)| low < high)
  );
  Ok(())
}

#[test]
fn rejects_fewer_than_two_non_overlay_emotes_and_formats_errors() -> anyhow::Result<()> {
  let one = sample_emote("only", "One", false);
  let only_one = [one.clone(), sample_emote("ov", "Overlay", true)];
  let err = Pool::new(&only_one, &one, &one)
    .err()
    .context("expected TooFew error")?;
  assert_eq!(err, PoolError::TooFew { found: 1 });
  assert_eq!(
    err.to_string(),
    "at least 2 non-overlay emotes are required (found 1)"
  );
  assert_eq!(
    PoolError::EndpointNotEligible.to_string(),
    "both start and end emotes must be enabled non-overlay emotes"
  );
  Ok(())
}

#[test]
fn spans_the_whole_alphabet() -> anyhow::Result<()> {
  let small = named(5);
  let pool = Pool::spanning(&small)?;
  assert_eq!(
    (pool.start_index(), pool.end_index(), pool.len()),
    (0, 4, 5)
  );
  let large = named(5000);
  let pool = Pool::spanning(&large)?;
  assert_eq!(usize::from(pool.len()), MAX_POOL_SIZE);
  assert_eq!(pool.start().id, "id00000");
  assert_eq!(pool.end().id, "id04999");
  assert!(matches!(
    Pool::spanning(&named(1)),
    Err(PoolError::TooFew { found: 1 })
  ));
  Ok(())
}
