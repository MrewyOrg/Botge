//! Root-only host administration subcommands and shared host helpers.

pub mod access;
pub mod backup;
pub mod import;
pub mod inspect;
pub mod pqc;
pub mod setup;
pub mod stack;
pub mod teardown;
pub mod update;

use std::{
  collections::BTreeMap,
  fs::{self, File},
  io::Read as _,
  os::unix::fs::PermissionsExt as _,
  path::{Path, PathBuf},
};

use anyhow::{Context as _, Result, ensure};
use serde_json::Value;
use sha2::{Digest as _, Sha256};
use tempfile::TempDir;

use crate::{
  InstanceName,
  config::InstanceConfig,
  runner::{CommandRunner, CommandSpec, SysEnv, run_checked},
};

/// Relative data directory aliases accepted when `WorkingDir` is `/app`.
const RELATIVE_DATA_DIRS: [&str; 4] = ["data", "data/", "./data", "./data/"];

/// System directories used by root administration commands (overrideable in tests).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostPaths {
  /// Directory storing `<name>.toml` instance configs (`/etc/botge-control`).
  pub config_dir: PathBuf,
  /// Systemd unit directory (`/etc/systemd/system`).
  pub systemd_dir: PathBuf,
  /// APT keyrings directory (`/etc/apt/keyrings`).
  pub apt_keyrings_dir: PathBuf,
  /// APT deb822 sources directory (`/etc/apt/sources.list.d`).
  pub apt_sources_dir: PathBuf,
  /// Installed `botge-control` binary path (`/usr/local/bin/botge-control`).
  pub binary_path: PathBuf,
  /// Base directory for per-instance control user homes (`/var/lib/botge-control`).
  pub home_base: PathBuf,
}

impl HostPaths {
  /// Returns the canonical production host paths.
  #[must_use]
  pub fn system() -> Self {
    Self {
      config_dir: PathBuf::from("/etc/botge-control"),
      systemd_dir: PathBuf::from("/etc/systemd/system"),
      apt_keyrings_dir: PathBuf::from("/etc/apt/keyrings"),
      apt_sources_dir: PathBuf::from("/etc/apt/sources.list.d"),
      binary_path: PathBuf::from("/usr/local/bin/botge-control"),
      home_base: PathBuf::from("/var/lib/botge-control"),
    }
  }
}

/// Returns the `<name>.toml` path inside `config_dir`.
#[must_use]
pub fn config_path_for(config_dir: &Path, name: &InstanceName) -> PathBuf {
  config_dir.join(format!("{name}.toml"))
}

/// Ensures the current process has effective UID `0` (root).
///
/// # Errors
///
/// Returns an error if querying the effective UID fails or if the process is not root.
pub async fn ensure_root(env: &impl SysEnv) -> Result<()> {
  let uid = env.effective_uid().await?;
  ensure!(
    uid == 0,
    "This command must be run as root (effective UID {uid})."
  );
  Ok(())
}

/// Computes the lowercase hexadecimal SHA-256 digest of the file at `path`.
///
/// # Errors
///
/// Returns an error if opening or reading `path` fails.
pub fn sha256_file(path: &Path) -> Result<String> {
  let mut file = File::open(path).context("Failed to open file for SHA-256.")?;
  let mut hasher = Sha256::new();
  let mut buf = [0_u8; 8192];
  loop {
    let read = file
      .read(&mut buf)
      .context("Failed to read file for SHA-256.")?;
    if read == 0 {
      break;
    }
    hasher.update(buf.get(..read).unwrap_or_default());
  }
  Ok(hex::encode(hasher.finalize()))
}

/// Verifies `actual_hex` against the entry for `filename` in `SHA256SUMS` text.
///
/// # Errors
///
/// Returns an error if `filename` is missing from `sums_text` or the digest mismatches.
pub fn verify_sha256sums(sums_text: &str, filename: &str, actual_hex: &str) -> Result<()> {
  for line in sums_text.lines() {
    let trimmed = line.trim();
    if trimmed.is_empty() {
      continue;
    }
    let mut parts = trimmed.splitn(2, char::is_whitespace);
    let expected = parts.next().unwrap_or_default().trim();
    let entry_name = parts
      .next()
      .unwrap_or_default()
      .trim()
      .trim_start_matches('*');
    if entry_name == filename {
      ensure!(
        expected.eq_ignore_ascii_case(actual_hex),
        "SHA-256 mismatch for {filename}: expected {expected}, got {actual_hex}."
      );
      return Ok(());
    }
  }
  anyhow::bail!("Missing SHA256SUMS entry for {filename}.")
}

/// Builds the rootless Docker environment map for `config`.
#[must_use]
pub fn rootless_env(config: &InstanceConfig) -> BTreeMap<String, String> {
  let mut env = BTreeMap::new();
  env.insert("HOME".to_owned(), config.home_dir.display().to_string());
  env.insert(
    "XDG_RUNTIME_DIR".to_owned(),
    config.runtime_dir.display().to_string(),
  );
  env.insert(
    "DOCKER_HOST".to_owned(),
    format!("unix://{}/docker.sock", config.runtime_dir.display()),
  );
  env
}

/// Checks whether a Docker inspect `.Config` or Compose service JSON resolves `BOTGE_DATA_DIR` to `/app/data`.
#[must_use]
pub fn data_dir_resolves_to_app_data(config_json: &Value) -> bool {
  let Some(obj) = config_json.as_object() else {
    return false;
  };
  let mut data_dir = "data";
  if let Some(env_list) = obj.get("Env").and_then(Value::as_array) {
    for item in env_list {
      if let Some(entry) = item.as_str()
        && let Some(val) = entry.strip_prefix("BOTGE_DATA_DIR=")
      {
        data_dir = val;
      }
    }
  } else if let Some(val) = obj
    .get("environment")
    .and_then(|env| env.get("BOTGE_DATA_DIR"))
    .and_then(Value::as_str)
  {
    data_dir = val;
  }

  if matches!(data_dir, "/app/data" | "/app/data/") {
    return true;
  }
  let working_dir = obj
    .get("WorkingDir")
    .or_else(|| obj.get("working_dir"))
    .and_then(Value::as_str)
    .unwrap_or("/app");
  working_dir == "/app" && RELATIVE_DATA_DIRS.contains(&data_dir)
}

/// Ensures `config.lock_path` is owned by `config.user` so non-root socket commands can open it.
///
/// # Errors
///
/// Returns an error if `chown` fails.
pub(crate) async fn ensure_lock_owned(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
) -> Result<()> {
  let lock = config.lock_path.display().to_string();
  let _out = run_checked(
    runner,
    &CommandSpec::new("chown").args(["-h", &config.user, &lock]),
  )
  .await?;
  Ok(())
}

/// Creates a `0700` staging directory under `config.home_dir` owned by `config.user`.
///
/// # Errors
///
/// Returns an error if creating the directory or transferring ownership fails.
pub(crate) async fn create_user_stage_dir(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
  prefix: &str,
) -> Result<TempDir> {
  fs::create_dir_all(&config.home_dir)?;
  let dir = tempfile::Builder::new()
    .prefix(prefix)
    .tempdir_in(&config.home_dir)?;
  fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700))?;
  chown_user_recursive(runner, config, dir.path()).await?;
  Ok(dir)
}

/// Recursively sets ownership of `path` to `config.user`.
///
/// # Errors
///
/// Returns an error if `chown` fails.
pub(crate) async fn chown_user_recursive(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
  path: &Path,
) -> Result<()> {
  let path_str = path.display().to_string();
  let _out = run_checked(
    runner,
    &CommandSpec::new("chown").args(["-R", &config.user, &path_str]),
  )
  .await?;
  Ok(())
}

/// Builds a `runuser -u <config.user> -- docker ...` [`CommandSpec`] for rootless Docker.
pub(crate) fn runuser_docker_spec(
  config: &InstanceConfig,
  env: &BTreeMap<String, String>,
  docker_args: Vec<String>,
) -> CommandSpec {
  let mut args = vec![
    "-u".to_owned(),
    config.user.clone(),
    "--".to_owned(),
    "docker".to_owned(),
  ];
  args.extend(docker_args);
  let mut spec = CommandSpec::new("runuser").args(args).cwd(&config.app_dir);
  spec.env.clone_from(env);
  spec
}

/// Recursively copies regular files and subdirectories from `src` to `dst`, rejecting symlinks.
///
/// # Errors
///
/// Returns an error if reading, copying, or encountering a symlink fails.
pub(crate) fn copy_dir_all(src: &Path, dst: &Path) -> Result<()> {
  fs::create_dir_all(dst)?;
  for entry in fs::read_dir(src)? {
    let entry = entry?;
    let meta = fs::symlink_metadata(entry.path())?;
    ensure!(
      !meta.file_type().is_symlink(),
      "Symlinks are not allowed in import source: {}",
      entry.path().display()
    );
    let target = dst.join(entry.file_name());
    if meta.is_dir() {
      copy_dir_all(&entry.path(), &target)?;
    } else {
      let _bytes = fs::copy(entry.path(), &target)?;
    }
  }
  Ok(())
}

#[cfg(test)]
#[path = "mod_tests.rs"]
mod tests;
