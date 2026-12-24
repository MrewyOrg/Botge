//! Rootless Docker host control plane, socket protocol, and deployment state.

#![cfg_attr(coverage_nightly, feature(coverage_attribute))]

pub mod admin;
pub mod app;
pub mod cli;
pub mod client;
pub mod compose;
pub mod config;
pub mod lock;
pub mod protocol;
pub mod runner;
pub mod server;
pub mod state;
pub mod templates;

use std::{fmt, fs, io::Write as _, os::unix::fs::PermissionsExt as _, path::Path};

use anyhow::{Context as _, Result, ensure};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use tempfile::NamedTempFile;

/// Maximum length of a control instance name.
const MAX_INSTANCE_NAME_LEN: usize = 24;

/// Length of the `sha256:` prefix plus 64 lowercase hexadecimal characters.
const DIGEST_LEN: usize = 7 + 64;

/// Validated control instance name matching `^[a-z_][a-z0-9_-]{0,23}$`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InstanceName(String);

impl InstanceName {
  /// Parses and validates an instance name.
  ///
  /// # Errors
  ///
  /// Returns an error if `raw` is empty, longer than 24 bytes, starts with an invalid character,
  /// or contains characters outside lowercase ASCII letters, digits, `_`, or `-`.
  pub fn parse(raw: &str) -> Result<Self> {
    ensure!(!raw.is_empty(), "Instance name must not be empty.");
    ensure!(
      raw.len() <= MAX_INSTANCE_NAME_LEN,
      "Instance name must be at most {MAX_INSTANCE_NAME_LEN} characters."
    );
    let mut bytes = raw.bytes();
    let first = bytes.next().context("Instance name must not be empty.")?;
    ensure!(
      first.is_ascii_lowercase() || first == b'_',
      "Instance name must start with a lowercase ASCII letter or underscore."
    );
    ensure!(
      bytes.all(|byte| byte.is_ascii_lowercase()
        || byte.is_ascii_digit()
        || byte == b'_'
        || byte == b'-'),
      "Instance name may contain only lowercase ASCII letters, digits, underscores, and hyphens."
    );
    Ok(Self(raw.to_owned()))
  }

  /// Returns the validated instance name as a string slice.
  #[must_use]
  pub fn as_str(&self) -> &str {
    &self.0
  }
}

impl fmt::Display for InstanceName {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(&self.0)
  }
}

impl AsRef<str> for InstanceName {
  fn as_ref(&self) -> &str {
    &self.0
  }
}

impl Serialize for InstanceName {
  fn serialize<S: Serializer>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error> {
    serializer.serialize_str(&self.0)
  }
}

impl<'de> Deserialize<'de> for InstanceName {
  fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
    let raw = String::deserialize(deserializer)?;
    Self::parse(&raw).map_err(serde::de::Error::custom)
  }
}

/// Services managed by digest-pinned deployments.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DeployService {
  /// Main Rust Discord bot container.
  Botge,
  /// Optional Q# quantum emote sidecar.
  Quantum,
  /// Optional `RDKit` organic chemistry sidecar.
  Chemistry,
  /// Optional harmonic path-integral analysis sidecar.
  Analysis,
  /// Optional `MuJoCo` emote-compose sidecar.
  Robotics,
  /// Chaotic planar three-body `LogH` sidecar (`compose.orbital.yaml`).
  Orbital,
}

impl DeployService {
  /// Returns the canonical service identifier.
  #[must_use]
  pub const fn as_str(self) -> &'static str {
    match self {
      Self::Botge => "botge",
      Self::Quantum => "quantum",
      Self::Chemistry => "chemistry",
      Self::Analysis => "analysis",
      Self::Robotics => "robotics",
      Self::Orbital => "orbital",
    }
  }

  /// Returns the Docker Compose service name.
  #[must_use]
  pub const fn compose_service(self) -> &'static str {
    self.as_str()
  }

  /// Returns the Docker Hub image repository for this service.
  #[must_use]
  pub const fn repository(self) -> &'static str {
    match self {
      Self::Botge => "mrewy/botge",
      Self::Quantum => "mrewy/botge-quantum",
      Self::Chemistry => "mrewy/botge-chemistry",
      Self::Analysis => "mrewy/botge-analysis",
      Self::Robotics => "mrewy/botge-robotics",
      Self::Orbital => "mrewy/botge-orbital",
    }
  }

  /// Returns the Compose environment variable controlling this service's image.
  #[must_use]
  pub const fn env_var(self) -> &'static str {
    match self {
      Self::Botge => "BOTGE_IMAGE",
      Self::Quantum => "BOTGE_QUANTUM_IMAGE",
      Self::Chemistry => "BOTGE_CHEMISTRY_IMAGE",
      Self::Analysis => "BOTGE_ANALYSIS_IMAGE",
      Self::Robotics => "BOTGE_ROBOTICS_IMAGE",
      Self::Orbital => "BOTGE_ORBITAL_IMAGE",
    }
  }

  /// Matches a repository name to its [`DeployService`], if known.
  #[must_use]
  pub fn from_repository(repository: &str) -> Option<Self> {
    match repository {
      "mrewy/botge" => Some(Self::Botge),
      "mrewy/botge-quantum" => Some(Self::Quantum),
      "mrewy/botge-chemistry" => Some(Self::Chemistry),
      "mrewy/botge-analysis" => Some(Self::Analysis),
      "mrewy/botge-robotics" => Some(Self::Robotics),
      "mrewy/botge-orbital" => Some(Self::Orbital),
      _ => None,
    }
  }
}

impl fmt::Display for DeployService {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(self.as_str())
  }
}

/// Services whose container logs may be queried over the control socket.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LogService {
  /// Main Rust Discord bot container.
  Botge,
  /// Optional Q# quantum emote sidecar.
  Quantum,
  /// Optional `RDKit` organic chemistry sidecar.
  Chemistry,
  /// Optional harmonic path-integral analysis sidecar.
  Analysis,
  /// Optional `MuJoCo` emote-compose sidecar.
  Robotics,
  /// Chaotic planar three-body `LogH` sidecar (`compose.orbital.yaml`).
  Orbital,
  /// Internal nginx media cache container.
  Nginx,
}

impl LogService {
  /// Returns the Docker Compose service name.
  #[must_use]
  pub const fn as_str(self) -> &'static str {
    match self {
      Self::Botge => "botge",
      Self::Quantum => "quantum",
      Self::Chemistry => "chemistry",
      Self::Analysis => "analysis",
      Self::Robotics => "robotics",
      Self::Orbital => "orbital",
      Self::Nginx => "nginx",
    }
  }
}

impl fmt::Display for LogService {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(self.as_str())
  }
}

/// Optional Compose overlay stacks managed per instance.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Stack {
  /// Loopback Activity HTTP API binding (`compose.activity.yaml`).
  Activity,
  /// Q# quantum emote sidecar (`compose.quantum.yaml`).
  Quantum,
  /// `RDKit` chemistry sidecar (`compose.chemistry.yaml`).
  Chemistry,
  /// Harmonic path-integral analysis sidecar (`compose.analysis.yaml`).
  Analysis,
  /// `MuJoCo` emote-compose sidecar (`compose.robotics.yaml`).
  Robotics,
  /// Chaotic planar three-body `LogH` sidecar (`compose.orbital.yaml`).
  Orbital,
}

impl Stack {
  /// Returns the canonical stack identifier.
  #[must_use]
  pub const fn as_str(self) -> &'static str {
    match self {
      Self::Activity => "activity",
      Self::Quantum => "quantum",
      Self::Chemistry => "chemistry",
      Self::Analysis => "analysis",
      Self::Robotics => "robotics",
      Self::Orbital => "orbital",
    }
  }

  /// Returns the Compose overlay filename for this stack.
  #[must_use]
  pub const fn compose_file(self) -> &'static str {
    match self {
      Self::Activity => "compose.activity.yaml",
      Self::Quantum => "compose.quantum.yaml",
      Self::Chemistry => "compose.chemistry.yaml",
      Self::Analysis => "compose.analysis.yaml",
      Self::Robotics => "compose.robotics.yaml",
      Self::Orbital => "compose.orbital.yaml",
    }
  }
}

impl fmt::Display for Stack {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(self.as_str())
  }
}

/// Validated OCI image digest matching `^sha256:[a-f0-9]{64}$`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ImageDigest(String);

impl ImageDigest {
  /// Parses and validates a `sha256:` image digest.
  ///
  /// # Errors
  ///
  /// Returns an error if `raw` does not start with `sha256:` followed by 64 lowercase hex digits.
  pub fn parse(raw: &str) -> Result<Self> {
    let hex_part = raw
      .strip_prefix("sha256:")
      .context("Image digest must start with 'sha256:'.")?;
    ensure!(
      raw.len() == DIGEST_LEN
        && hex_part
          .bytes()
          .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f')),
      "Image digest must be 'sha256:' followed by 64 lowercase hex characters."
    );
    Ok(Self(raw.to_owned()))
  }

  /// Returns the digest string as a slice.
  #[must_use]
  pub fn as_str(&self) -> &str {
    &self.0
  }
}

impl fmt::Display for ImageDigest {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(&self.0)
  }
}

impl AsRef<str> for ImageDigest {
  fn as_ref(&self) -> &str {
    &self.0
  }
}

impl Serialize for ImageDigest {
  fn serialize<S: Serializer>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error> {
    serializer.serialize_str(&self.0)
  }
}

impl<'de> Deserialize<'de> for ImageDigest {
  fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
    let raw = String::deserialize(deserializer)?;
    Self::parse(&raw).map_err(serde::de::Error::custom)
  }
}

/// Validated digest-pinned Botge image reference (`<repo>@sha256:<64-hex>`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ImageRef(String);

impl ImageRef {
  /// Constructs a digest-pinned image reference for `service` and `digest`.
  #[must_use]
  pub fn from_service_digest(service: DeployService, digest: &ImageDigest) -> Self {
    Self(format!("{}@{digest}", service.repository()))
  }

  /// Parses and validates a digest-pinned image reference for a known Botge repository.
  ///
  /// # Errors
  ///
  /// Returns an error if the repository is unknown or the digest is invalid.
  pub fn parse(raw: &str) -> Result<Self> {
    let (repo, digest_raw) = raw
      .split_once('@')
      .context("Image reference must contain '@' separating repository and digest.")?;
    let service = DeployService::from_repository(repo)
      .with_context(|| format!("Unknown Botge image repository: {repo}"))?;
    let digest = ImageDigest::parse(digest_raw)?;
    Ok(Self::from_service_digest(service, &digest))
  }

  /// Returns the full `<repo>@sha256:...` reference as a string slice.
  #[must_use]
  pub fn as_str(&self) -> &str {
    &self.0
  }
}

impl fmt::Display for ImageRef {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(&self.0)
  }
}

impl AsRef<str> for ImageRef {
  fn as_ref(&self) -> &str {
    &self.0
  }
}

impl Serialize for ImageRef {
  fn serialize<S: Serializer>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error> {
    serializer.serialize_str(&self.0)
  }
}

impl<'de> Deserialize<'de> for ImageRef {
  fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
    let raw = String::deserialize(deserializer)?;
    Self::parse(&raw).map_err(serde::de::Error::custom)
  }
}

/// Atomically writes `bytes` to `path` with Unix permissions `mode`, creating parent directories.
///
/// # Errors
///
/// Returns an error if `path` has no parent, directory creation fails, or writing/persisting fails.
pub(crate) fn write_atomic(path: &Path, bytes: &[u8], mode: u32) -> Result<()> {
  let parent = path
    .parent()
    .context("Target file path must have a parent directory.")?;
  fs::create_dir_all(parent).context("Failed to create parent directory.")?;
  let mut temp = NamedTempFile::new_in(parent).context("Failed to create temporary file.")?;
  temp
    .write_all(bytes)
    .context("Failed to write temporary file.")?;
  temp
    .as_file()
    .set_permissions(fs::Permissions::from_mode(mode))
    .context("Failed to set file permissions.")?;
  temp
    .as_file()
    .sync_all()
    .context("Failed to sync temporary file.")?;
  temp
    .persist(path)
    .map_err(|err| anyhow::anyhow!("Failed to persist {}: {}", path.display(), err.error))?;
  Ok(())
}

#[cfg(test)]
mod conformance_tests;
#[cfg(test)]
#[path = "lib_tests.rs"]
mod tests;
