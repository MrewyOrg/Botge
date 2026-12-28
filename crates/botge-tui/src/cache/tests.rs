//! Unit tests for `botge_tui::cache`.
#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "cache tests assert persistence, eviction, and clear outcomes directly"
)]

use std::fs;

use anyhow::Result;
use tempfile::tempdir;

use super::{DiskCache, sanitize_key};
use crate::wire::CatalogPage;

#[test]
fn caches_snapshots_prunes_media_and_clears() -> Result<()> {
  let dir = tempdir()?;
  let cache = DiskCache::new(dir.path(), 10);
  assert_eq!(sanitize_key("../evil:id"), "evilid");
  assert_eq!(sanitize_key("a-b_c"), "a-b_c");
  assert_eq!(sanitize_key("///"), "default");
  assert!(cache.load_snapshot("111").is_none());
  assert!(cache.load_media("missing").is_none());
  assert_eq!(cache.total_bytes(), 0);
  // Save small media under budget (no pruning triggered).
  cache.save_media("tiny", b"12")?;
  cache.clear()?;

  let page = CatalogPage {
    message: "ok".to_owned(),
    emotes: Vec::new(),
    can_manage_emotes: true,
    can_compose_discovery: false,
  };
  cache.save_snapshot("111", &page)?;
  assert_eq!(cache.load_snapshot("111"), Some(page));

  // Corrupt snapshot returns None cleanly.
  fs::write(dir.path().join("snapshots/bad.json"), b"{bad")?;
  assert!(cache.load_snapshot("bad").is_none());

  cache.save_media("k1", b"123456")?;
  assert_eq!(cache.load_media("k1").as_deref(), Some(&b"123456"[..]));
  // Subdirectories inside media/ are ignored by pruning and sizing.
  fs::create_dir_all(dir.path().join("media/ignored-sub"))?;
  #[cfg(unix)]
  drop(std::os::unix::fs::symlink(
    dir.path().join("missing-target"),
    dir.path().join("media/dangling"),
  ));
  fs::write(dir.path().join("media/extra1.bin"), b"123456")?;
  cache.save_media("k2", b"abcdef")?;
  // Ensure loop `break` branch runs when multiple files exist and first eviction satisfies budget.
  let small_cap = DiskCache::new(dir.path().join("multi"), 8);
  small_cap.save_media("m1", b"1234")?;
  small_cap.save_media("m2", b"5678")?;
  small_cap.save_media("m3", b"90ab")?;
  let media_files = fs::read_dir(dir.path().join("media"))?
    .flatten()
    .filter(|e| e.metadata().is_ok_and(|m| m.is_file()))
    .count();
  assert_eq!(media_files, 1);
  assert!(cache.total_bytes() > 0);
  // Also cover prune_media when directory is missing.
  cache.prune_media(&dir.path().join("nonexistent-dir"));

  cache.clear()?;
  cache.clear()?;
  assert_eq!(cache.total_bytes(), 0);
  Ok(())
}
