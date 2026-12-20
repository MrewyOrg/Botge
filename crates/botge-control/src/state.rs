//! Atomic deployment state (`state.json`) and per-service digest rollback history.

use std::{
  collections::{BTreeMap, BTreeSet},
  fs,
  io::ErrorKind,
  path::Path,
};

use anyhow::{Context as _, Result, ensure};
use serde::{Deserialize, Serialize};

use crate::{DeployService, ImageRef};

/// Current schema version for `state.json`.
pub const STATE_VERSION: u8 = 1;

/// Private file permissions enforced on `state.json`.
const STATE_FILE_MODE: u32 = 0o600;

/// One verified deployment entry in a service's rollback history.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HistoryEntry {
  /// Digest-pinned image reference that passed readiness verification.
  pub image: ImageRef,
  /// Unix timestamp (seconds) when verification completed.
  pub deployed_at_unix: u64,
  /// Calling peer UID from `SO_PEERCRED`, if available.
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub peer_uid: Option<u32>,
  /// Calling peer PID from `SO_PEERCRED`, if available.
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub peer_pid: Option<i32>,
}

/// Pinned image and bounded rollback history for one service.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ServiceState {
  /// Currently pinned image reference.
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub current: Option<ImageRef>,
  /// Verified deployment history ordered newest-first.
  #[serde(default)]
  pub history: Vec<HistoryEntry>,
}

/// Persistent control-plane state stored atomically in `<app_dir>/state.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ControlState {
  /// Schema version (must equal [`STATE_VERSION`]).
  pub version: u8,
  /// Per-service deployment state.
  #[serde(default)]
  pub services: BTreeMap<DeployService, ServiceState>,
}

impl Default for ControlState {
  fn default() -> Self {
    Self {
      version: STATE_VERSION,
      services: BTreeMap::new(),
    }
  }
}

impl ControlState {
  /// Loads `state.json` from `path`, returning an empty default state if the file does not exist.
  ///
  /// # Errors
  ///
  /// Returns an error if reading, JSON parsing, or schema version validation fails.
  pub fn load(path: &Path) -> Result<Self> {
    let raw = match fs::read_to_string(path) {
      Ok(content) => content,
      Err(err) if err.kind() == ErrorKind::NotFound => return Ok(Self::default()),
      Err(err) => return Err(err).context("Failed to read state file."),
    };
    let state: Self = serde_json::from_str(&raw).context("Failed to parse state file.")?;
    ensure!(
      state.version == STATE_VERSION,
      "Unsupported state.json version: {}",
      state.version
    );
    Ok(state)
  }

  /// Serializes `state.json` to pretty JSON bytes with a trailing newline.
  ///
  /// # Errors
  ///
  /// Returns an error if serialization fails.
  pub(crate) fn to_json_bytes(&self) -> Result<Vec<u8>> {
    let mut encoded =
      serde_json::to_string_pretty(self).context("Failed to serialize state.json.")?;
    encoded.push('\n');
    Ok(encoded.into_bytes())
  }

  /// Atomically writes pre-encoded `state.json` bytes to `path` with `0600` permissions.
  ///
  /// # Errors
  ///
  /// Returns an error if temp-file creation, permission setting, or persisting fails.
  pub(crate) fn save_encoded_atomic(path: &Path, encoded: &[u8]) -> Result<()> {
    crate::write_atomic(path, encoded, STATE_FILE_MODE)
  }

  /// Atomically writes `state.json` to `path` with `0600` permissions.
  ///
  /// # Errors
  ///
  /// Returns an error if serialization, temp-file creation, permission setting, or persisting fails.
  pub fn save_atomic(&self, path: &Path) -> Result<()> {
    let encoded = self.to_json_bytes()?;
    Self::save_encoded_atomic(path, &encoded)
  }

  /// Records a verified deployment for `service`, deduplicating and capping history at `retention`.
  ///
  /// After a rollback the current image is not the newest entry. The entries it was rolled back
  /// from move behind the oldest one first, so the next rollback steps back to the image that ran
  /// before this deploy, not to one the operator already rolled away from. They stay in history,
  /// protected from `prune`, until retention drops them.
  pub fn record_deploy(&mut self, service: DeployService, entry: HistoryEntry, retention: usize) {
    let service_state = self.services.entry(service).or_default();
    let current = service_state.current.as_ref();
    if let Some(at) = service_state
      .history
      .iter()
      .position(|existing| Some(&existing.image) == current)
    {
      service_state.history.rotate_left(at);
    }
    service_state.current = Some(entry.image.clone());
    service_state
      .history
      .retain(|existing| existing.image != entry.image);
    service_state.history.insert(0, entry);
    if retention > 0 {
      service_state.history.truncate(retention);
    } else {
      service_state.history.clear();
    }
  }

  /// Returns the currently pinned image reference for `service`, if any.
  #[must_use]
  pub fn current(&self, service: DeployService) -> Option<&ImageRef> {
    self
      .services
      .get(&service)
      .and_then(|state| state.current.as_ref())
  }

  /// Pins `image` as current for `service` without reordering its history (a rollback).
  pub fn set_current(&mut self, service: DeployService, image: ImageRef) {
    self.services.entry(service).or_default().current = Some(image);
  }

  /// Returns whether `image` is in the verified rollback history of `service`.
  #[must_use]
  pub fn in_history(&self, service: DeployService, image: &ImageRef) -> bool {
    self
      .services
      .get(&service)
      .is_some_and(|state| state.history.iter().any(|entry| entry.image == *image))
  }

  /// Returns the next older verified image for `service`: the history entry after the current
  /// one, or the newest entry that is not current when the current image is not in history.
  #[must_use]
  pub fn previous_digest(&self, service: DeployService) -> Option<&ImageRef> {
    let service_state = self.services.get(&service)?;
    let current = service_state.current.as_ref();
    let mut images = service_state.history.iter().map(|entry| &entry.image);
    match service_state
      .history
      .iter()
      .position(|entry| Some(&entry.image) == current)
    {
      Some(at) => images.nth(at + 1),
      None => images.find(|image| Some(*image) != current),
    }
  }

  /// Returns all image references protected from `prune` (current and rollback history).
  #[must_use]
  pub fn protected_images(&self) -> BTreeSet<ImageRef> {
    let mut protected = BTreeSet::new();
    for service_state in self.services.values() {
      if let Some(current) = &service_state.current {
        protected.insert(current.clone());
      }
      for entry in &service_state.history {
        protected.insert(entry.image.clone());
      }
    }
    protected
  }
}

#[cfg(test)]
#[path = "state_tests.rs"]
mod tests;
