//! Attestation-verified `self-update` from GitHub Releases.

use std::{fs, time::Duration};

use anyhow::{Context as _, Result, ensure};
use sha2::{Digest as _, Sha256};
use tempfile::tempdir;

use crate::{
  admin::{HostPaths, ensure_root, setup::install_systemd_units, verify_sha256sums},
  config::InstanceConfig,
  runner::{CommandRunner, CommandSpec, SysEnv, run_checked},
};

/// GitHub repository slug used for release downloads and provenance attestation checks.
pub const REPO_SLUG: &str = "MrewyOrg/Botge";

/// Workflow identity required by `gh attestation verify --signer-workflow`.
pub const SIGNER_WORKFLOW: &str = "MrewyOrg/Botge/.github/workflows/_release-deploy.yml";

/// Offline Sigstore/in-toto attestation bundle asset published alongside release binaries.
pub const BUNDLE_ASSET: &str = "botge-control.intoto.jsonl";

/// Timeout applied to individual HTTPS release downloads.
const DOWNLOAD_TIMEOUT: Duration = Duration::from_secs(60);

/// Release binary download capability (mockable in tests).
pub trait ReleaseFetcher: Send + Sync {
  /// Downloads the raw bytes at `url`.
  fn fetch_bytes(&self, url: &str) -> impl Future<Output = Result<Vec<u8>>> + Send;
}

/// Live HTTPS release fetcher backed by `reqwest::Client`.
#[derive(Debug, Default, Clone)]
pub struct HttpReleaseFetcher {
  /// Underlying HTTP client.
  client: reqwest::Client,
}

#[cfg_attr(coverage_nightly, coverage(off))]
impl ReleaseFetcher for HttpReleaseFetcher {
  async fn fetch_bytes(&self, url: &str) -> Result<Vec<u8>> {
    let resp = self
      .client
      .get(url)
      .timeout(DOWNLOAD_TIMEOUT)
      .header(reqwest::header::USER_AGENT, "botge-control")
      .send()
      .await
      .context("Failed to fetch release URL.")?
      .error_for_status()
      .context("HTTP error fetching release URL.")?;
    let bytes = resp.bytes().await?;
    Ok(bytes.to_vec())
  }
}

/// Validates a GitHub Release tag name (`^[A-Za-z0-9._-]+$`, no `..`).
///
/// # Errors
///
/// Returns an error if `tag` is empty, contains `..`, or has disallowed characters.
pub fn validate_release_tag(tag: &str) -> Result<()> {
  ensure!(!tag.is_empty(), "Release version tag must not be empty.");
  ensure!(
    !tag.contains(".."),
    "Release version tag must not contain '..'."
  );
  ensure!(
    tag
      .bytes()
      .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-')),
    "Release version tag contains invalid characters."
  );
  Ok(())
}

/// Returns the GitHub Releases base download URL for `version` (or `latest`).
#[must_use]
pub fn release_base_url(version: Option<&str>) -> String {
  version.map_or_else(
    || format!("https://github.com/{REPO_SLUG}/releases/latest/download"),
    |tag| format!("https://github.com/{REPO_SLUG}/releases/download/{tag}"),
  )
}

/// Computes the binary asset name and `(binary_url, sha256sums_url)` for `version` and `arch`.
#[must_use]
pub fn release_asset_urls(version: Option<&str>, arch: &str) -> (String, String, String) {
  let asset = format!("botge-control-linux-{arch}");
  let base = release_base_url(version);
  (
    asset.clone(),
    format!("{base}/{asset}"),
    format!("{base}/SHA256SUMS"),
  )
}

/// Maps a CPU architecture string to the release artifact architecture suffix.
///
/// # Errors
///
/// Returns an error on unsupported CPU architectures.
pub fn release_arch_for(arch: &str) -> Result<&'static str> {
  match arch {
    "x86_64" => Ok("amd64"),
    "aarch64" => Ok("arm64"),
    other => anyhow::bail!("Unsupported architecture for self-update: {other}"),
  }
}

/// Maps `std::env::consts::ARCH` to the release artifact architecture suffix.
///
/// # Errors
///
/// Returns an error on unsupported CPU architectures.
pub fn current_release_arch() -> Result<&'static str> {
  release_arch_for(std::env::consts::ARCH)
}

/// Downloads, SHA-256 + attestation verifies, and atomically installs a new `botge-control` binary.
///
/// # Errors
///
/// Returns an error if not root, download fails, SHA-256 or `gh attestation verify` fails, or
/// replacing the binary or refreshing systemd units fails.
pub async fn run_self_update(
  runner: &impl CommandRunner,
  env: &impl SysEnv,
  fetcher: &impl ReleaseFetcher,
  paths: &HostPaths,
  version: Option<&str>,
  arch: &str,
) -> Result<String> {
  ensure_root(env).await?;
  if let Some(tag) = version {
    validate_release_tag(tag)?;
  }
  let (asset_name, bin_url, sums_url) = release_asset_urls(version, arch);
  let bundle_url = format!("{}/{BUNDLE_ASSET}", release_base_url(version));
  let sums_bytes = fetcher.fetch_bytes(&sums_url).await?;
  let sums_text = String::from_utf8(sums_bytes).context("SHA256SUMS is not valid UTF-8.")?;
  let bundle_bytes = fetcher.fetch_bytes(&bundle_url).await?;
  let bin_bytes = fetcher.fetch_bytes(&bin_url).await?;

  let stage_dir = tempdir()?;
  let staged_bin = stage_dir.path().join(&asset_name);
  let staged_bundle = stage_dir.path().join(BUNDLE_ASSET);
  crate::write_atomic(&staged_bin, &bin_bytes, 0o755)?;
  crate::write_atomic(&staged_bundle, &bundle_bytes, 0o644)?;

  let actual_hex = hex::encode(Sha256::digest(&bin_bytes));
  verify_sha256sums(&sums_text, &asset_name, &actual_hex)?;

  let staged_str = staged_bin.display().to_string();
  let bundle_str = staged_bundle.display().to_string();
  run_checked(
    runner,
    &CommandSpec::new("gh").args([
      "attestation",
      "verify",
      &staged_str,
      "--bundle",
      &bundle_str,
      "--repo",
      REPO_SLUG,
      "--signer-workflow",
      SIGNER_WORKFLOW,
    ]),
  )
  .await?;

  crate::write_atomic(&paths.binary_path, &bin_bytes, 0o755)?;

  let bin_str = paths.binary_path.display().to_string();
  let _out = run_checked(runner, &CommandSpec::new(bin_str).args(["refresh-units"])).await?;
  Ok(actual_hex)
}

/// Re-renders and reloads systemd units for every `<name>.toml` in `paths.config_dir`.
///
/// # Errors
///
/// Returns an error if reading config directory or installing units fails.
pub async fn refresh_all_instance_units(
  runner: &impl CommandRunner,
  paths: &HostPaths,
) -> Result<()> {
  if !paths.config_dir.is_dir() {
    return Ok(());
  }
  for entry in fs::read_dir(&paths.config_dir)?.flatten() {
    let path = entry.path();
    if path.extension().and_then(|ext| ext.to_str()) == Some("toml") {
      let config = InstanceConfig::load(&path)?;
      let _units = install_systemd_units(runner, paths, &config).await?;
    }
  }
  Ok(())
}

#[cfg(test)]
#[path = "update_tests.rs"]
mod tests;
