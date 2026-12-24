//! Attestation-verified `self-update` from GitHub Container Registry (`ghcr.io`).

use std::{collections::BTreeMap, fs, time::Duration};

use anyhow::{Context as _, Result, ensure};
use botge_pqc::{PinnedTrustStore, ReleaseSignature, verify_release_sums};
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

/// Hybrid post-quantum signature asset covering `SHA256SUMS`.
pub const PQC_SIG_ASSET: &str = "SHA256SUMS.pqc.sig";

/// Whether `self-update` permits releases without `SHA256SUMS.pqc.sig` when keys are pinned.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LegacyUnsignedPolicy {
  /// Reject releases lacking a hybrid PQC signature when a trust store is configured.
  Reject,
  /// Allow unsigned legacy releases during rollout migration (still verifies if present).
  Allow,
}

/// Post-quantum signature verification policy applied during `self-update`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PqcUpdatePolicy {
  /// Pinned hybrid release verifying keys.
  pub trust_store: PinnedTrustStore,
  /// Policy when `SHA256SUMS.pqc.sig` is absent from the release manifest.
  pub legacy_unsigned: LegacyUnsignedPolicy,
}

/// Target release tag, architecture, and verification policy for `self-update`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UpdateRequest<'a> {
  /// Optional release tag (defaults to `latest`).
  pub version: Option<&'a str>,
  /// Target release architecture suffix (`amd64` or `arm64`).
  pub arch: &'a str,
  /// Hybrid post-quantum signature policy.
  pub policy: &'a PqcUpdatePolicy,
}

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

/// Finds the optional `sha256:...` digest of the OCI layer annotated with `title`.
///
/// Returns `Ok(None)` only when no layer carries `title`.
///
/// # Errors
///
/// Returns an error if a matching layer exists with a non-`sha256:` digest.
fn find_optional_layer_digest<'a>(
  manifest: &'a OciManifest,
  title: &str,
) -> Result<Option<&'a str>> {
  let Some(layer) = manifest.layers.iter().find(|desc| {
    desc
      .annotations
      .get(OCI_TITLE_ANNOTATION)
      .map(String::as_str)
      == Some(title)
  }) else {
    return Ok(None);
  };
  ensure!(
    layer.digest.starts_with("sha256:"),
    "Invalid OCI layer digest for {title}: {}",
    layer.digest
  );
  Ok(Some(&layer.digest))
}

/// Finds the `sha256:...` digest of the OCI layer annotated with `title`.
///
/// # Errors
///
/// Returns an error if the layer is missing or has a non-`sha256:` digest.
fn find_layer_digest<'a>(manifest: &'a OciManifest, title: &str) -> Result<&'a str> {
  find_optional_layer_digest(manifest, title)?
    .with_context(|| format!("Missing OCI layer for {title}."))
}

/// Parses `manifest_bytes` and validates the optional [`PQC_SIG_ASSET`] layer digest.
///
/// # Errors
///
/// Returns an error if `manifest_bytes` is invalid JSON or the signature layer has a non-`sha256:`
/// digest.
#[cfg(test)]
pub(crate) fn check_pqc_sig_layer_digest(manifest_bytes: &[u8]) -> Result<Option<String>> {
  let manifest: OciManifest =
    serde_json::from_slice(manifest_bytes).context("Invalid OCI manifest JSON.")?;
  Ok(find_optional_layer_digest(&manifest, PQC_SIG_ASSET)?.map(str::to_owned))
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

/// Fetched and digest-verified release blobs downloaded from GHCR.
struct FetchedReleaseAssets {
  /// Raw executable bytes.
  bin_bytes: Vec<u8>,
  /// Offline Sigstore/in-toto attestation bundle bytes.
  bundle_bytes: Vec<u8>,
  /// Raw `SHA256SUMS` bytes for signature verification.
  sums_bytes: Vec<u8>,
  /// Optional `SHA256SUMS.pqc.sig` bytes when published in the OCI manifest.
  pqc_sig_bytes: Option<Vec<u8>>,
  /// Lowercase hex SHA-256 digest of `bin_bytes`.
  actual_hex: String,
}

/// Fetches and digest-verifies the binary, `SHA256SUMS`, attestation bundle, and optional PQC sig.
///
/// # Errors
///
/// Returns an error if token, manifest, or blob retrieval or digest verification fails.
async fn fetch_verified_ghcr_assets(
  fetcher: &impl ReleaseFetcher,
  tag: &str,
  asset_name: &str,
) -> Result<FetchedReleaseAssets> {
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

  let bundle_bytes = fetcher
    .fetch_bytes(&ghcr_blob_url(bundle_digest), token, None)
    .await?;
  let _bundle_hex = verify_blob_digest(&bundle_bytes, bundle_digest, BUNDLE_ASSET)?;

  let pqc_sig_bytes =
    if let Some(pqc_digest) = find_optional_layer_digest(&manifest, PQC_SIG_ASSET)? {
      let sig_bytes = fetcher
        .fetch_bytes(&ghcr_blob_url(pqc_digest), token, None)
        .await?;
      let _sig_hex = verify_blob_digest(&sig_bytes, pqc_digest, PQC_SIG_ASSET)?;
      Some(sig_bytes)
    } else {
      None
    };

  let bin_bytes = fetcher
    .fetch_bytes(&ghcr_blob_url(bin_digest), token, None)
    .await?;
  let actual_hex = verify_blob_digest(&bin_bytes, bin_digest, asset_name)?;

  Ok(FetchedReleaseAssets {
    bin_bytes,
    bundle_bytes,
    sums_bytes,
    pqc_sig_bytes,
    actual_hex,
  })
}

/// Downloads, verifies (SHA-256 + attestation), and atomically installs `botge-control`.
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
  let policy = PqcUpdatePolicy {
    trust_store: PinnedTrustStore::default(),
    legacy_unsigned: LegacyUnsignedPolicy::Allow,
  };
  let request = UpdateRequest {
    version,
    arch,
    policy: &policy,
  };
  run_self_update_with_policy(runner, env, fetcher, paths, &request).await
}

/// Downloads, SHA-256 + attestation + optional PQC verifies, and installs `botge-control`.
///
/// # Errors
///
/// Returns an error if not root, download fails, SHA-256, PQC signature policy, or
/// `gh attestation verify` fails, or replacing the binary or refreshing units fails.
pub async fn run_self_update_with_policy(
  runner: &impl CommandRunner,
  env: &impl SysEnv,
  fetcher: &impl ReleaseFetcher,
  paths: &HostPaths,
  request: &UpdateRequest<'_>,
) -> Result<String> {
  ensure_root(env).await?;
  let tag = request.version.unwrap_or("latest");
  validate_release_tag(tag)?;

  let asset_name = binary_asset_name(request.arch);
  let assets = fetch_verified_ghcr_assets(fetcher, tag, &asset_name).await?;
  let sums_text =
    std::str::from_utf8(&assets.sums_bytes).context("SHA256SUMS is not valid UTF-8.")?;
  verify_sha256sums(sums_text, &asset_name, &assets.actual_hex)?;

  verify_pqc_release_signature(
    &assets.sums_bytes,
    assets.pqc_sig_bytes.as_deref(),
    request.policy,
  )?;

  let stage_dir = tempdir()?;
  let staged_bin = stage_dir.path().join(&asset_name);
  let staged_bundle = stage_dir.path().join(BUNDLE_ASSET);
  crate::write_atomic(&staged_bin, &assets.bin_bytes, 0o755)?;
  crate::write_atomic(&staged_bundle, &assets.bundle_bytes, 0o644)?;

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

  crate::write_atomic(&paths.binary_path, &assets.bin_bytes, 0o755)?;

  let bin_str = paths.binary_path.display().to_string();
  let _out = run_checked(runner, &CommandSpec::new(bin_str).args(["refresh-units"])).await?;
  Ok(assets.actual_hex)
}

/// Applies `policy` to the optional `SHA256SUMS.pqc.sig` blob.
///
/// # Errors
///
/// Returns an error if the signature is present and fails verification, or absent when required.
pub(crate) fn verify_pqc_release_signature(
  sums_bytes: &[u8],
  sig_bytes: Option<&[u8]>,
  policy: &PqcUpdatePolicy,
) -> Result<()> {
  if policy.trust_store.is_empty() {
    return Ok(());
  }
  let Some(raw_sig) = sig_bytes else {
    ensure!(
      policy.legacy_unsigned == LegacyUnsignedPolicy::Allow,
      "Release is missing {PQC_SIG_ASSET}; pass --allow-legacy-unsigned only during rollout."
    );
    return Ok(());
  };
  let release_sig: ReleaseSignature =
    serde_json::from_slice(raw_sig).context("Invalid SHA256SUMS.pqc.sig JSON.")?;
  let _key_id = verify_release_sums(sums_bytes, &release_sig, &policy.trust_store)?;
  Ok(())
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
