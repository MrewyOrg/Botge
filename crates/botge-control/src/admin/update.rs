//! Attestation-verified `self-update` from GitHub Container Registry (`ghcr.io`).

use std::{collections::BTreeMap, fs, time::Duration};

use anyhow::{Context as _, Result, ensure};
use serde::Deserialize;
use sha2::{Digest as _, Sha256};
use tempfile::tempdir;

use crate::{
  admin::{HostPaths, ensure_root, setup::install_systemd_units, verify_sha256sums},
  config::InstanceConfig,
  runner::{CommandRunner, CommandSpec, SysEnv, run_checked},
};

/// GitHub repository slug used for provenance attestation verification.
pub const REPO_SLUG: &str = "MrewyOrg/Botge";

/// GHCR package path storing `botge-control` OCI artifacts.
pub const GHCR_PACKAGE: &str = "mrewyorg/botge-control";

/// Workflow identity required by `gh attestation verify --signer-workflow`.
pub const SIGNER_WORKFLOW: &str = "MrewyOrg/Botge/.github/workflows/_release-deploy.yml";

/// Offline Sigstore/in-toto attestation bundle asset published in the OCI artifact.
pub const BUNDLE_ASSET: &str = "botge-control.intoto.jsonl";

/// OCI image manifest media type requested from GHCR.
const OCI_MANIFEST_MEDIA_TYPE: &str = "application/vnd.oci.image.manifest.v1+json";

/// OCI annotation key naming each published file layer.
const OCI_TITLE_ANNOTATION: &str = "org.opencontainers.image.title";

/// Timeout applied to individual HTTPS release downloads.
const DOWNLOAD_TIMEOUT: Duration = Duration::from_secs(60);

/// Release artifact download capability (mockable in tests).
pub trait ReleaseFetcher: Send + Sync {
  /// Downloads the raw bytes at `url`, optionally sending a bearer token and `Accept` header.
  fn fetch_bytes(
    &self,
    url: &str,
    bearer_token: Option<&str>,
    accept: Option<&str>,
  ) -> impl Future<Output = Result<Vec<u8>>> + Send;
}

/// Live HTTPS release fetcher backed by `reqwest::Client`.
#[derive(Debug, Default, Clone)]
pub struct HttpReleaseFetcher {
  /// Underlying HTTP client.
  client: reqwest::Client,
}

#[cfg_attr(coverage_nightly, coverage(off))]
impl ReleaseFetcher for HttpReleaseFetcher {
  async fn fetch_bytes(
    &self,
    url: &str,
    bearer_token: Option<&str>,
    accept: Option<&str>,
  ) -> Result<Vec<u8>> {
    let mut req = self
      .client
      .get(url)
      .timeout(DOWNLOAD_TIMEOUT)
      .header(reqwest::header::USER_AGENT, "botge-control");
    if let Some(token) = bearer_token {
      req = req.bearer_auth(token);
    }
    if let Some(media) = accept {
      req = req.header(reqwest::header::ACCEPT, media);
    }
    let resp = req
      .send()
      .await
      .context("Failed to fetch release URL.")?
      .error_for_status()
      .context("HTTP error fetching release URL.")?;
    let bytes = resp.bytes().await?;
    Ok(bytes.to_vec())
  }
}

/// Anonymous GHCR bearer token response.
#[derive(Debug, Deserialize)]
struct GhcrTokenResponse {
  /// Bearer token string for registry v2 calls.
  token: String,
}

/// Minimal OCI manifest model containing layer descriptors.
#[derive(Debug, Deserialize)]
struct OciManifest {
  /// Artifact file layers.
  layers: Vec<OciDescriptor>,
}

/// Minimal OCI layer descriptor.
#[derive(Debug, Deserialize)]
struct OciDescriptor {
  /// Content-addressable `sha256:...` digest.
  digest: String,
  /// Layer annotations including `org.opencontainers.image.title`.
  #[serde(default)]
  annotations: BTreeMap<String, String>,
}

/// Validates an OCI tag name (`^[A-Za-z0-9._-]+$`, no `..`).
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

/// Returns the GHCR anonymous pull token URL for [`GHCR_PACKAGE`].
#[must_use]
pub fn ghcr_token_url() -> String {
  format!("https://ghcr.io/token?service=ghcr.io&scope=repository:{GHCR_PACKAGE}:pull")
}

/// Returns the GHCR OCI manifest URL for `tag`.
#[must_use]
pub fn ghcr_manifest_url(tag: &str) -> String {
  format!("https://ghcr.io/v2/{GHCR_PACKAGE}/manifests/{tag}")
}

/// Returns the GHCR OCI blob URL for `digest`.
#[must_use]
pub fn ghcr_blob_url(digest: &str) -> String {
  format!("https://ghcr.io/v2/{GHCR_PACKAGE}/blobs/{digest}")
}

/// Returns the binary asset filename for release architecture `arch`.
#[must_use]
pub fn binary_asset_name(arch: &str) -> String {
  format!("botge-control-linux-{arch}")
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

/// Finds the `sha256:...` digest of the OCI layer annotated with `title`.
///
/// # Errors
///
/// Returns an error if the layer is missing or has a non-`sha256:` digest.
fn find_layer_digest<'a>(manifest: &'a OciManifest, title: &str) -> Result<&'a str> {
  let layer = manifest
    .layers
    .iter()
    .find(|desc| {
      desc
        .annotations
        .get(OCI_TITLE_ANNOTATION)
        .map(String::as_str)
        == Some(title)
    })
    .with_context(|| format!("Missing OCI layer for {title}."))?;
  ensure!(
    layer.digest.starts_with("sha256:"),
    "Invalid OCI layer digest for {title}: {}",
    layer.digest
  );
  Ok(&layer.digest)
}

/// Verifies `bytes` against an expected `sha256:<hex>` descriptor digest, returning lowercase hex.
///
/// # Errors
///
/// Returns an error if the SHA-256 digest of `bytes` does not match `expected_digest`.
fn verify_blob_digest(bytes: &[u8], expected_digest: &str, label: &str) -> Result<String> {
  let actual_hex = hex::encode(Sha256::digest(bytes));
  let prefixed = format!("sha256:{actual_hex}");
  ensure!(
    prefixed == expected_digest,
    "OCI blob digest mismatch for {label}: expected {expected_digest}, got {prefixed}."
  );
  Ok(actual_hex)
}

/// Fetches and digest-verifies the binary, `SHA256SUMS`, and attestation bundle from GHCR.
///
/// # Errors
///
/// Returns an error if token, manifest, or blob retrieval or digest verification fails.
async fn fetch_verified_ghcr_assets(
  fetcher: &impl ReleaseFetcher,
  tag: &str,
  asset_name: &str,
) -> Result<(Vec<u8>, Vec<u8>, String, String)> {
  let token_bytes = fetcher.fetch_bytes(&ghcr_token_url(), None, None).await?;
  let token_resp: GhcrTokenResponse =
    serde_json::from_slice(&token_bytes).context("Invalid GHCR token JSON.")?;
  ensure!(
    !token_resp.token.is_empty(),
    "GHCR returned an empty token."
  );
  let token = Some(token_resp.token.as_str());

  let manifest_bytes = fetcher
    .fetch_bytes(
      &ghcr_manifest_url(tag),
      token,
      Some(OCI_MANIFEST_MEDIA_TYPE),
    )
    .await?;
  let manifest: OciManifest =
    serde_json::from_slice(&manifest_bytes).context("Invalid OCI manifest JSON.")?;

  let bin_digest = find_layer_digest(&manifest, asset_name)?;
  let sums_digest = find_layer_digest(&manifest, "SHA256SUMS")?;
  let bundle_digest = find_layer_digest(&manifest, BUNDLE_ASSET)?;

  let sums_bytes = fetcher
    .fetch_bytes(&ghcr_blob_url(sums_digest), token, None)
    .await?;
  let _sums_hex = verify_blob_digest(&sums_bytes, sums_digest, "SHA256SUMS")?;
  let sums_text = String::from_utf8(sums_bytes).context("SHA256SUMS is not valid UTF-8.")?;

  let bundle_bytes = fetcher
    .fetch_bytes(&ghcr_blob_url(bundle_digest), token, None)
    .await?;
  let _bundle_hex = verify_blob_digest(&bundle_bytes, bundle_digest, BUNDLE_ASSET)?;

  let bin_bytes = fetcher
    .fetch_bytes(&ghcr_blob_url(bin_digest), token, None)
    .await?;
  let actual_hex = verify_blob_digest(&bin_bytes, bin_digest, asset_name)?;

  Ok((bin_bytes, bundle_bytes, sums_text, actual_hex))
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
  let tag = version.unwrap_or("latest");
  validate_release_tag(tag)?;

  let asset_name = binary_asset_name(arch);
  let (bin_bytes, bundle_bytes, sums_text, actual_hex) =
    fetch_verified_ghcr_assets(fetcher, tag, &asset_name).await?;
  verify_sha256sums(&sums_text, &asset_name, &actual_hex)?;

  let stage_dir = tempdir()?;
  let staged_bin = stage_dir.path().join(&asset_name);
  let staged_bundle = stage_dir.path().join(BUNDLE_ASSET);
  crate::write_atomic(&staged_bin, &bin_bytes, 0o755)?;
  crate::write_atomic(&staged_bundle, &bundle_bytes, 0o644)?;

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
