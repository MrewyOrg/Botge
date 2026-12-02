//! Instance configuration schema, path derivation, and atomic TOML persistence.

use std::{
  collections::BTreeSet,
  fs,
  path::{Component, Path, PathBuf},
};

use anyhow::{Context as _, Result, ensure};
use serde::{Deserialize, Serialize};

use crate::{InstanceName, Stack};

/// Default number of verified deployment digests retained per service.
pub const DEFAULT_ROLLBACK_RETENTION: usize = 5;

/// Default timeout in seconds when waiting for Compose service readiness.
pub const DEFAULT_WAIT_TIMEOUT_SECS: u64 = 120;

/// Minimum allowed rollback history retention.
const MIN_ROLLBACK_RETENTION: usize = 1;

/// Maximum allowed rollback history retention.
const MAX_ROLLBACK_RETENTION: usize = 20;

/// Minimum allowed Compose wait timeout in seconds.
const MIN_WAIT_TIMEOUT_SECS: u64 = 10;

/// Maximum allowed Compose wait timeout in seconds.
const MAX_WAIT_TIMEOUT_SECS: u64 = 900;

/// File permissions applied to saved instance configuration files.
const CONFIG_FILE_MODE: u32 = 0o644;

/// Configuration for one isolated `botge-control` instance (`/etc/botge-control/<name>.toml`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InstanceConfig {
  /// Validated instance identifier.
  pub name: InstanceName,
  /// Dedicated Linux UID owning rootless Docker and application state.
  pub uid: u32,
  /// Dedicated Linux user name (matches `name`).
  pub user: String,
  /// Socket access group (`<name>_trigger`).
  pub group: String,
  /// Home directory of the control account (`/var/lib/botge-control/<name>`).
  pub home_dir: PathBuf,
  /// Application Compose directory (`/var/lib/botge-control/<name>/botge`).
  pub app_dir: PathBuf,
  /// XDG runtime directory (`/run/user/<uid>`).
  pub runtime_dir: PathBuf,
  /// Control Unix domain socket path (`/run/botge-control/<name>.sock`).
  pub socket_path: PathBuf,
  /// Advisory `flock` path (`/run/user/<uid>/<name>.lock`).
  pub lock_path: PathBuf,
  /// Enabled optional Compose overlay stacks.
  #[serde(default)]
  pub stacks: Vec<Stack>,
  /// Number of verified digests retained in rollback history per service.
  #[serde(default = "default_rollback_retention")]
  pub rollback_retention: usize,
  /// Timeout in seconds for Compose `--wait`.
  #[serde(default = "default_wait_timeout_secs")]
  pub wait_timeout_secs: u64,
}

/// Serde default helper for [`InstanceConfig::rollback_retention`].
const fn default_rollback_retention() -> usize {
  DEFAULT_ROLLBACK_RETENTION
}

/// Serde default helper for [`InstanceConfig::wait_timeout_secs`].
const fn default_wait_timeout_secs() -> u64 {
  DEFAULT_WAIT_TIMEOUT_SECS
}

impl InstanceConfig {
  /// Builds a canonical configuration for a newly provisioned instance.
  #[must_use]
  pub fn for_new(name: InstanceName, uid: u32, stacks: Vec<Stack>) -> Self {
    let home_dir = PathBuf::from("/var/lib/botge-control").join(name.as_str());
    let app_dir = home_dir.join("botge");
    let runtime_dir = PathBuf::from(format!("/run/user/{uid}"));
    let socket_path = PathBuf::from("/run/botge-control").join(format!("{name}.sock"));
    let lock_path = runtime_dir.join(format!("{name}.lock"));
    Self {
      user: name.as_str().to_owned(),
      group: format!("{name}_trigger"),
      name,
      uid,
      home_dir,
      app_dir,
      runtime_dir,
      socket_path,
      lock_path,
      stacks,
      rollback_retention: DEFAULT_ROLLBACK_RETENTION,
      wait_timeout_secs: DEFAULT_WAIT_TIMEOUT_SECS,
    }
  }

  /// Validates invariants on UID, account names, paths, bounds, and stack uniqueness.
  ///
  /// # Errors
  ///
  /// Returns an error if any field violates security or operational bounds.
  pub fn validate(&self) -> Result<()> {
    ensure!(self.uid > 0, "Control account UID must not be root (0).");
    ensure!(
      self.user == self.name.as_str(),
      "Control user '{}' must match instance name '{}'.",
      self.user,
      self.name
    );
    ensure!(
      !self.group.trim().is_empty(),
      "Control group must not be empty."
    );
    for (label, path) in [
      ("home_dir", &self.home_dir),
      ("app_dir", &self.app_dir),
      ("runtime_dir", &self.runtime_dir),
      ("socket_path", &self.socket_path),
      ("lock_path", &self.lock_path),
    ] {
      validate_safe_abs_path(label, path)?;
    }
    ensure!(
      (MIN_ROLLBACK_RETENTION..=MAX_ROLLBACK_RETENTION).contains(&self.rollback_retention),
      "rollback_retention must be between {MIN_ROLLBACK_RETENTION} and {MAX_ROLLBACK_RETENTION}."
    );
    ensure!(
      (MIN_WAIT_TIMEOUT_SECS..=MAX_WAIT_TIMEOUT_SECS).contains(&self.wait_timeout_secs),
      "wait_timeout_secs must be between {MIN_WAIT_TIMEOUT_SECS} and {MAX_WAIT_TIMEOUT_SECS}."
    );
    let mut seen = BTreeSet::new();
    for stack in &self.stacks {
      ensure!(seen.insert(*stack), "Duplicate stack in config: {stack}");
    }
    Ok(())
  }

  /// Parses and validates an [`InstanceConfig`] from TOML text.
  ///
  /// # Errors
  ///
  /// Returns an error if TOML decoding or validation fails.
  pub fn parse_toml(raw: &str) -> Result<Self> {
    let config: Self = toml::from_str(raw).context("Failed to parse instance config TOML.")?;
    config.validate()?;
    Ok(config)
  }

  /// Serializes this validated configuration to TOML.
  ///
  /// # Errors
  ///
  /// Returns an error if validation or TOML serialization fails.
  pub fn to_toml(&self) -> Result<String> {
    self.validate()?;
    toml::to_string_pretty(self).context("Failed to serialize instance config TOML.")
  }

  /// Reads and validates an [`InstanceConfig`] from `path`.
  ///
  /// # Errors
  ///
  /// Returns an error if the file cannot be read, parsed, or validated.
  pub fn load(path: &Path) -> Result<Self> {
    let raw = fs::read_to_string(path).context("Failed to read instance config.")?;
    Self::parse_toml(&raw)
  }

  /// Atomically writes this validated configuration to `path` with mode `0644`.
  ///
  /// # Errors
  ///
  /// Returns an error if validation, directory creation, writing, or persisting fails.
  pub fn save_atomic(&self, path: &Path) -> Result<()> {
    let content = self.to_toml()?;
    crate::write_atomic(path, content.as_bytes(), CONFIG_FILE_MODE)
  }
}

/// Ensures `path` is absolute and contains no `..` parent-directory traversal components.
///
/// # Errors
///
/// Returns an error if `path` is relative or contains `..` components.
fn validate_safe_abs_path(label: &str, path: &Path) -> Result<()> {
  ensure!(path.is_absolute(), "{label} must be an absolute path.");
  ensure!(
    !path
      .components()
      .any(|component| matches!(component, Component::ParentDir)),
    "{label} must not contain '..' components."
  );
  Ok(())
}

#[cfg(test)]
#[path = "config_tests.rs"]
mod tests;
