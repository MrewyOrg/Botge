//! Bounded on-disk cache for guild catalog snapshots and downloaded emote media.

use std::{
  fs,
  path::{Path, PathBuf},
  time::SystemTime,
};

use anyhow::{Context as _, Result};
use sha2::{Digest as _, Sha256};

use crate::wire::CatalogPage;

/// Subdirectory holding JSON guild catalog snapshots.
const SNAPSHOTS_DIR: &str = "snapshots";
/// Subdirectory holding raw downloaded emote images.
const MEDIA_DIR: &str = "media";

/// Disk cache rooted at the user's XDG cache directory.
#[derive(Clone, Debug)]
pub struct DiskCache {
  /// Root cache directory.
  root: PathBuf,
  /// Maximum total bytes kept inside `media/`.
  media_limit_bytes: u64,
}

impl DiskCache {
  /// Creates a cache rooted at `root` with a byte cap on cached media.
  #[must_use]
  pub fn new(root: impl Into<PathBuf>, media_limit_bytes: u64) -> Self {
    Self {
      root: root.into(),
      media_limit_bytes,
    }
  }

  /// Returns the cache directory path for a guild snapshot.
  fn snapshot_path(&self, guild_id: &str) -> PathBuf {
    let safe_id = sanitize_key(guild_id);
    self
      .root
      .join(SNAPSHOTS_DIR)
      .join(format!("{safe_id}.json"))
  }

  /// Returns the cache file path for a media URL key.
  fn media_path(&self, key: &str) -> PathBuf {
    let digest = Sha256::digest(key.as_bytes());
    let hex = digest
      .iter()
      .fold(String::with_capacity(64), |mut out, byte| {
        use std::fmt::Write as _;
        let _written = write!(out, "{byte:02x}");
        out
      });
    self.root.join(MEDIA_DIR).join(format!("{hex}.bin"))
  }

  /// Loads a cached guild catalog snapshot, returning `None` on miss or corruption.
  #[must_use]
  pub fn load_snapshot(&self, guild_id: &str) -> Option<CatalogPage> {
    let bytes = fs::read(self.snapshot_path(guild_id)).ok()?;
    serde_json::from_slice(&bytes).ok()
  }

  /// Saves a guild catalog snapshot to disk.
  ///
  /// # Errors
  ///
  /// Returns an error if creating directories, serializing JSON, or writing fails.
  pub fn save_snapshot(&self, guild_id: &str, page: &CatalogPage) -> Result<()> {
    let path = self.snapshot_path(guild_id);
    if let Some(parent) = path.parent() {
      fs::create_dir_all(parent).context("Failed to create snapshot cache directory")?;
    }
    let body = serde_json::to_vec(page).context("Failed to serialize catalog snapshot")?;
    fs::write(&path, body).context("Failed to write snapshot cache file")
  }

  /// Loads cached raw media bytes for `key`, returning `None` on miss.
  #[must_use]
  pub fn load_media(&self, key: &str) -> Option<Vec<u8>> {
    fs::read(self.media_path(key)).ok()
  }

  /// Stores raw media bytes and evicts oldest files until total size fits within the cap.
  ///
  /// # Errors
  ///
  /// Returns an error if creating the cache directory or writing the media file fails.
  pub fn save_media(&self, key: &str, bytes: &[u8]) -> Result<()> {
    let media_dir = self.root.join(MEDIA_DIR);
    fs::create_dir_all(&media_dir).context("Failed to create media cache directory")?;
    let path = self.media_path(key);
    fs::write(&path, bytes).context("Failed to write media cache file")?;
    self.prune_media(&media_dir);
    Ok(())
  }

  /// Computes the total byte size of all cached snapshots and media files.
  #[must_use]
  pub fn total_bytes(&self) -> u64 {
    dir_size(&self.root.join(SNAPSHOTS_DIR)).saturating_add(dir_size(&self.root.join(MEDIA_DIR)))
  }

  /// Removes all cached snapshots and emote media files.
  ///
  /// # Errors
  ///
  /// Returns an error if deleting an existing cache directory fails.
  pub fn clear(&self) -> Result<()> {
    for sub in [SNAPSHOTS_DIR, MEDIA_DIR] {
      let dir = self.root.join(sub);
      if dir.exists() {
        fs::remove_dir_all(&dir).context("Failed to clear cache directory")?;
      }
    }
    Ok(())
  }

  /// Evicts oldest media files until the directory size is within `self.media_limit_bytes`.
  fn prune_media(&self, dir: &Path) {
    let Ok(entries) = fs::read_dir(dir) else {
      return;
    };
    let mut files: Vec<(PathBuf, u64, SystemTime)> = Vec::new();
    let mut total = 0_u64;
    for entry in entries.flatten() {
      let path = entry.path();
      if let Some(meta) = regular_file_meta(&path) {
        let len = meta.len();
        let modified = meta.modified().unwrap_or(SystemTime::UNIX_EPOCH);
        total = total.saturating_add(len);
        files.push((path, len, modified));
      }
    }
    if total <= self.media_limit_bytes {
      return;
    }
    files.sort_by_key(|(_path, _len, modified)| *modified);
    for (path, len, _modified) in files {
      if total <= self.media_limit_bytes {
        break;
      }
      if fs::remove_file(&path).is_ok() {
        total = total.saturating_sub(len);
      }
    }
  }
}

/// Retains only ASCII alphanumeric characters, `-`, and `_` in snapshot filenames.
fn sanitize_key(raw: &str) -> String {
  let cleaned: String = raw
    .chars()
    .filter(|ch| ch.is_ascii_alphanumeric() || matches!(ch, '-' | '_'))
    .collect();
  if cleaned.is_empty() {
    "default".to_owned()
  } else {
    cleaned
  }
}

/// Returns metadata when `path` resolves to an accessible regular file.
fn regular_file_meta(path: &Path) -> Option<fs::Metadata> {
  fs::metadata(path).ok().filter(fs::Metadata::is_file)
}

/// Sums the sizes of regular files directly inside `dir`.
fn dir_size(dir: &Path) -> u64 {
  let Ok(entries) = fs::read_dir(dir) else {
    return 0;
  };
  let mut total = 0_u64;
  for entry in entries.flatten() {
    if let Some(meta) = regular_file_meta(&entry.path()) {
      total = total.saturating_add(meta.len());
    }
  }
  total
}

#[cfg(test)]
mod tests;
