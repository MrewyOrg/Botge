//! Post-quantum key management, audit-chain persistence, and release co-signing helpers.

use std::{
  fs,
  os::unix::fs::PermissionsExt as _,
  path::{Path, PathBuf},
};

use anyhow::{Context as _, Result, ensure};
use botge_pqc::{
  AuditChain, HybridKemPublicKey, HybridKemSecretKey, HybridSigningKey, HybridVerifyingKey,
  PinnedTrustStore, pinned_release_trust_store, sign_release_sums,
};

use crate::{
  InstanceName, admin::chown_user_recursive, config::InstanceConfig, runner::CommandRunner,
};

/// Environment variable supplying the 128-hex-character hybrid release signing seed.
pub const RELEASE_SIGNING_KEY_ENV: &str = "BOTGE_CONTROL_PQC_SIGNING_KEY";

/// Filename of the hybrid KEM secret seed inside `<config_dir>/<instance>.pqc/`.
pub const KEM_SECRET_FILE: &str = "kem.secret.json";

/// Filename of the hybrid KEM public key inside `<config_dir>/<instance>.pqc/`.
pub const KEM_PUBLIC_FILE: &str = "kem.public.json";

/// Filename of the hybrid backup signing secret seed inside `<config_dir>/<instance>.pqc/`.
pub const SIG_SECRET_FILE: &str = "sig.secret.json";

/// Filename of the hybrid backup verifying key inside `<config_dir>/<instance>.pqc/`.
pub const SIG_PUBLIC_FILE: &str = "sig.public.json";

/// Filename of the control-user audit signing secret seed inside `<app_dir>/.pqc/`.
pub const AUDIT_SECRET_FILE: &str = "audit-sig.secret.json";

/// Filename of the root-pinned audit verifying key inside `<config_dir>/<instance>.pqc/`.
pub const AUDIT_PUBLIC_FILE: &str = "audit-sig.public.json";

/// Filename of the hash-chained signed audit log inside `<app_dir>/`.
pub const AUDIT_CHAIN_FILE: &str = "state.chain.json";

/// Filename of the encrypted backup payload produced by `backup --pqc`.
pub const PQC_BACKUP_PAYLOAD_FILE: &str = "botge.redb.pqc";

/// Filename of the signed backup manifest produced by `backup --pqc`.
pub const PQC_BACKUP_MANIFEST_FILE: &str = "backup.pqc.manifest.json";

/// Returns the root-only key directory `<config_dir>/<instance>.pqc/`.
#[must_use]
pub fn root_key_dir(config_dir: &Path, instance: &InstanceName) -> PathBuf {
  config_dir.join(format!("{instance}.pqc"))
}

/// Returns the control-user audit key directory `<app_dir>/.pqc/`.
#[must_use]
pub fn audit_key_dir(app_dir: &Path) -> PathBuf {
  app_dir.join(".pqc")
}

/// Returns the audit chain path `<app_dir>/state.chain.json`.
#[must_use]
pub fn audit_chain_path(app_dir: &Path) -> PathBuf {
  app_dir.join(AUDIT_CHAIN_FILE)
}

/// Loads a [`HybridKemPublicKey`] JSON file from `path`.
///
/// # Errors
///
/// Returns an error if reading or parsing fails.
pub fn load_kem_public_key(path: &Path) -> Result<HybridKemPublicKey> {
  let raw = fs::read_to_string(path)
    .with_context(|| format!("Failed to read KEM public key: {}", path.display()))?;
  serde_json::from_str(&raw).context("Invalid KEM public key JSON.")
}

/// Loads a [`HybridKemSecretKey`] JSON file from `path`.
///
/// # Errors
///
/// Returns an error if reading or parsing fails.
pub fn load_kem_secret_key(path: &Path) -> Result<HybridKemSecretKey> {
  let raw = fs::read_to_string(path)
    .with_context(|| format!("Failed to read KEM secret key: {}", path.display()))?;
  HybridKemSecretKey::from_secret_json(&raw)
}

/// Loads a [`HybridSigningKey`] JSON file from `path`.
///
/// # Errors
///
/// Returns an error if reading or parsing fails.
pub fn load_signing_key(path: &Path) -> Result<HybridSigningKey> {
  let raw = fs::read_to_string(path)
    .with_context(|| format!("Failed to read signing secret key: {}", path.display()))?;
  HybridSigningKey::from_secret_json(&raw)
}

/// Loads a [`HybridVerifyingKey`] JSON file from `path`.
///
/// # Errors
///
/// Returns an error if reading or parsing fails.
pub fn load_verifying_key(path: &Path) -> Result<HybridVerifyingKey> {
  let raw = fs::read_to_string(path)
    .with_context(|| format!("Failed to read verifying key: {}", path.display()))?;
  serde_json::from_str(&raw).context("Invalid verifying key JSON.")
}

/// Loads a [`PinnedTrustStore`] JSON file from `path`, or falls back to the compiled release store.
///
/// # Errors
///
/// Returns an error if reading or parsing the trust store fails.
pub fn load_release_trust_store(path: Option<&Path>) -> Result<PinnedTrustStore> {
  let Some(store_path) = path else {
    return pinned_release_trust_store();
  };
  let raw = fs::read_to_string(store_path)
    .with_context(|| format!("Failed to read PQC trust store: {}", store_path.display()))?;
  if let Ok(store) = serde_json::from_str::<PinnedTrustStore>(&raw) {
    return Ok(store);
  }
  let vk: HybridVerifyingKey =
    serde_json::from_str(&raw).context("Invalid PQC trust store or verifying key JSON.")?;
  PinnedTrustStore::single(vk)
}

/// Generates instance backup KEM/signature keys (root-only) and audit signing keys (control-user).
///
/// # Errors
///
/// Returns an error if any target key file already exists, key generation fails, writing fails,
/// or ownership transfer fails.
pub async fn run_keygen(
  runner: &impl CommandRunner,
  config_dir: &Path,
  config: &InstanceConfig,
) -> Result<(String, String, String)> {
  let root_dir = root_key_dir(config_dir, &config.name);
  let kem_secret_path = root_dir.join(KEM_SECRET_FILE);
  let kem_public_path = root_dir.join(KEM_PUBLIC_FILE);
  let sig_secret_path = root_dir.join(SIG_SECRET_FILE);
  let sig_public_path = root_dir.join(SIG_PUBLIC_FILE);
  let audit_public_path = root_dir.join(AUDIT_PUBLIC_FILE);

  let app_pqc_dir = audit_key_dir(&config.app_dir);
  let audit_secret_path = app_pqc_dir.join(AUDIT_SECRET_FILE);

  for existing in [
    &kem_secret_path,
    &sig_secret_path,
    &audit_secret_path,
    &audit_public_path,
  ] {
    ensure!(
      !existing.exists(),
      "PQC key already exists (refusing to overwrite): {}",
      existing.display()
    );
  }

  let kem_secret = HybridKemSecretKey::generate()?;
  let kem_public = kem_secret.public_key();
  let sig_secret = HybridSigningKey::generate()?;
  let sig_public = sig_secret.verifying_key();
  let audit_secret = HybridSigningKey::generate()?;
  let audit_public = audit_secret.verifying_key();

  fs::create_dir_all(&root_dir)?;
  fs::set_permissions(&root_dir, fs::Permissions::from_mode(0o700))?;
  let root_secrets = [
    (&kem_secret_path, kem_secret.to_secret_json()),
    (&sig_secret_path, sig_secret.to_secret_json()),
  ];
  for (path, content) in root_secrets {
    crate::write_atomic(path, content.as_bytes(), 0o600)?;
  }
  write_pretty_json(&kem_public_path, &kem_public, 0o644)?;
  write_pretty_json(&sig_public_path, &sig_public, 0o644)?;
  write_pretty_json(&audit_public_path, &audit_public, 0o644)?;

  fs::create_dir_all(&app_pqc_dir)?;
  fs::set_permissions(&app_pqc_dir, fs::Permissions::from_mode(0o700))?;
  crate::write_atomic(
    &audit_secret_path,
    audit_secret.to_secret_json().as_bytes(),
    0o600,
  )?;
  chown_user_recursive(runner, config, &app_pqc_dir).await?;

  Ok((
    kem_secret.fingerprint(),
    sig_secret.fingerprint(),
    audit_secret.fingerprint(),
  ))
}

/// Returns human-readable fingerprints for all PQC public keys of `config`.
///
/// # Errors
///
/// Returns an error if any public key file is missing or malformed.
pub fn run_key_inspect(config_dir: &Path, config: &InstanceConfig) -> Result<String> {
  let root_dir = root_key_dir(config_dir, &config.name);
  let kem_pk = load_kem_public_key(&root_dir.join(KEM_PUBLIC_FILE))?;
  let sig_vk = load_verifying_key(&root_dir.join(SIG_PUBLIC_FILE))?;
  let audit_vk = load_verifying_key(&root_dir.join(AUDIT_PUBLIC_FILE))?;
  Ok(format!(
    "kem:   {}\nsig:   {} (id: {})\naudit: {} (id: {})",
    kem_pk.fingerprint()?,
    sig_vk.fingerprint()?,
    sig_vk.key_id()?,
    audit_vk.fingerprint()?,
    audit_vk.key_id()?,
  ))
}

/// Generates a release signing keypair, writing the public key JSON and optionally the hex seed.
///
/// # Errors
///
/// Returns an error if `public_out` or `seed_out` already exists or file writes fail.
pub fn run_keygen_release(public_out: &Path, seed_out: Option<&Path>) -> Result<(String, String)> {
  ensure!(
    !public_out.exists(),
    "Refusing to overwrite existing public key: {}",
    public_out.display()
  );
  if let Some(seed_path) = seed_out {
    ensure!(
      !seed_path.exists(),
      "Refusing to overwrite existing seed file: {}",
      seed_path.display()
    );
  }
  let sk = HybridSigningKey::generate()?;
  let vk = sk.verifying_key();
  write_pretty_json(public_out, &vk, 0o644)?;
  if let Some(seed_path) = seed_out {
    crate::write_atomic(
      seed_path,
      format!("{}\n", sk.to_seed_hex()).as_bytes(),
      0o600,
    )?;
  }
  Ok((sk.key_id().to_string(), sk.fingerprint()))
}

/// Signs raw `SHA256SUMS` at `sums_path` with `seed_hex` and writes `ReleaseSignature` to `out`.
///
/// # Errors
///
/// Returns an error if the seed is invalid, reading `sums_path` fails, signing fails, or writing
/// `out` fails.
pub fn run_sign_release(sums_path: &Path, out_path: &Path, seed_hex: &str) -> Result<String> {
  let sk = HybridSigningKey::from_seed_hex(seed_hex)?;
  let sums_bytes = fs::read(sums_path)
    .with_context(|| format!("Failed to read SHA256SUMS: {}", sums_path.display()))?;
  let release_sig = sign_release_sums(&sums_bytes, &sk);
  let key_id = release_sig.signature.key_id.to_string();
  write_pretty_json(out_path, &release_sig, 0o644)?;
  Ok(key_id)
}

/// Initializes `<app_dir>/state.chain.json` anchored at the current `state.json`.
///
/// # Errors
///
/// Returns an error if the chain already exists, the audit key is missing, or writing fails.
pub async fn run_audit_init(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
  timestamp_unix: u64,
) -> Result<usize> {
  let chain_path = audit_chain_path(&config.app_dir);
  ensure!(
    !chain_path.exists(),
    "Audit chain already exists: {}",
    chain_path.display()
  );
  let state_bytes = read_state_bytes_or_empty(&config.app_dir.join("state.json"))?;
  let signer = load_signing_key(&audit_key_dir(&config.app_dir).join(AUDIT_SECRET_FILE))?;
  let chain = AuditChain::init_genesis(&state_bytes, timestamp_unix, &signer);
  write_pretty_json(&chain_path, &chain, 0o600)?;
  chown_user_recursive(runner, config, &chain_path).await?;
  Ok(chain.entries.len())
}

/// Verifies `<app_dir>/state.chain.json` against the root-pinned audit key and `state.json`.
///
/// # Errors
///
/// Returns an error if the chain, state, or pinned key is missing, malformed, or verification
/// fails.
pub fn run_audit_verify(config_dir: &Path, config: &InstanceConfig) -> Result<usize> {
  let chain = read_audit_chain(&audit_chain_path(&config.app_dir))?;
  let audit_vk =
    load_verifying_key(&root_key_dir(config_dir, &config.name).join(AUDIT_PUBLIC_FILE))?;
  let trust_store = PinnedTrustStore::single(audit_vk)?;
  let state_bytes = read_state_bytes_or_empty(&config.app_dir.join("state.json"))?;
  chain.verify(&state_bytes, &trust_store)?;
  Ok(chain.entries.len())
}

/// Reads `state.chain.json`, signs `action` over `new_state_bytes`, and returns the updated chain.
///
/// # Errors
///
/// Returns an error if reading or parsing the audit chain, loading the signing key, or appending
/// the entry fails.
fn read_and_append_audit(
  app_dir: &Path,
  chain_path: &Path,
  action: &str,
  new_state_bytes: &[u8],
  timestamp_unix: u64,
) -> Result<AuditChain> {
  let mut chain = read_audit_chain(chain_path)?;
  let signer = load_signing_key(&audit_key_dir(app_dir).join(AUDIT_SECRET_FILE))?;
  let _tip = chain.append(action, new_state_bytes, timestamp_unix, &signer)?;
  Ok(chain)
}

/// Loads `state.chain.json`, signs `action` over `new_state_bytes`, and returns the updated chain
/// without writing to disk so callers can validate auditing before mutating `state.json`.
///
/// # Errors
///
/// Returns an error if the audit chain file exists but cannot be parsed or signed.
pub(crate) fn prepare_state_audit_if_enabled(
  app_dir: &Path,
  action: &str,
  new_state_bytes: &[u8],
  timestamp_unix: u64,
) -> Result<Option<AuditChain>> {
  let chain_path = audit_chain_path(app_dir);
  if !chain_path.exists() {
    return Ok(None);
  }
  Ok(Some(read_and_append_audit(
    app_dir,
    &chain_path,
    action,
    new_state_bytes,
    timestamp_unix,
  )?))
}

/// Atomically persists a prepared [`AuditChain`] to `<app_dir>/state.chain.json`.
///
/// # Errors
///
/// Returns an error if serialization or atomic writing fails.
pub(crate) fn write_state_audit(app_dir: &Path, chain: &AuditChain) -> Result<()> {
  write_pretty_json(&audit_chain_path(app_dir), chain, 0o600)
}

/// Appends a signed audit entry after `state.json` is saved when auditing is enabled on disk.
///
/// # Errors
///
/// Returns an error if the audit chain file exists but cannot be parsed, signed, or saved.
pub fn append_state_audit_if_enabled(
  app_dir: &Path,
  action: &str,
  timestamp_unix: u64,
) -> Result<()> {
  let chain_path = audit_chain_path(app_dir);
  if !chain_path.exists() {
    return Ok(());
  }
  let state_bytes = read_state_bytes_or_empty(&app_dir.join("state.json"))?;
  let chain = read_and_append_audit(app_dir, &chain_path, action, &state_bytes, timestamp_unix)?;
  write_state_audit(app_dir, &chain)
}

/// Serializes `value` as pretty JSON with a trailing newline and writes it atomically.
///
/// # Errors
///
/// Returns an error if serialization or atomic writing fails.
pub(crate) fn write_pretty_json<T: serde::Serialize>(
  path: &Path,
  value: &T,
  mode: u32,
) -> Result<()> {
  let mut encoded = serde_json::to_string_pretty(value)?;
  encoded.push('\n');
  crate::write_atomic(path, encoded.as_bytes(), mode)
}

/// Reads and parses an [`AuditChain`] JSON file from `path`.
///
/// # Errors
///
/// Returns an error if reading or JSON parsing fails.
fn read_audit_chain(path: &Path) -> Result<AuditChain> {
  let raw = fs::read_to_string(path)
    .with_context(|| format!("Failed to read audit chain: {}", path.display()))?;
  serde_json::from_str(&raw).context("Invalid audit chain JSON.")
}

/// Reads `state.json` raw bytes, or returns empty bytes when the file does not exist yet.
///
/// # Errors
///
/// Returns an error if reading fails for any reason other than `NotFound`.
fn read_state_bytes_or_empty(path: &Path) -> Result<Vec<u8>> {
  match fs::read(path) {
    Ok(bytes) => Ok(bytes),
    Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(Vec::new()),
    Err(err) => Err(err).context("Failed to read state.json for audit hashing."),
  }
}

#[cfg(test)]
#[path = "pqc_tests.rs"]
mod tests;
