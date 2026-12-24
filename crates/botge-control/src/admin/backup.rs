//! Verified offline `redb` backup and restore operations.

use std::{
  collections::BTreeMap, fmt::Write as _, fs, os::unix::fs::PermissionsExt as _, path::Path,
};

use anyhow::{Context as _, Result, ensure};
use serde_json::Value;

use crate::{
  admin::{
    create_user_stage_dir, data_dir_resolves_to_app_data, ensure_lock_owned, runuser_docker_spec,
    sha256_file, verify_sha256sums,
  },
  compose::{compose_env, compose_files},
  config::InstanceConfig,
  lock::{ControlLock, LockMode, LockOutcome},
  runner::{CommandRunner, CommandSpec, run_all_checked, run_checked},
  state::ControlState,
};

/// Creates a verified offline backup of `botge.redb` in a new `dest_dir` (`0700`).
///
/// # Errors
///
/// Returns an error if `dest_dir` already exists, the lock is busy, `botge` is not running,
/// `/app/data` validation fails, or copying/verification/restart fails.
pub async fn run_backup(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
  dest_dir: &Path,
) -> Result<()> {
  run_backup_inner(runner, config, dest_dir, None).await
}

/// Creates a verified, PQC-encrypted and signed offline backup (`botge.redb.pqc`).
///
/// # Errors
///
/// Returns an error if `dest_dir` already exists, PQC keys are missing, database verification
/// fails, sealing fails, or restarting `botge` fails.
pub async fn run_backup_pqc(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
  dest_dir: &Path,
  config_dir: &Path,
  recipient_path: Option<&Path>,
) -> Result<()> {
  run_backup_inner(runner, config, dest_dir, Some((config_dir, recipient_path))).await
}

/// Shared offline backup implementation with optional hybrid PQC sealing.
///
/// # Errors
///
/// Returns an error if preflight, backup verification, sealing, or restart fails.
async fn run_backup_inner(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
  dest_dir: &Path,
  pqc_target: Option<(&Path, Option<&Path>)>,
) -> Result<()> {
  ensure!(
    !dest_dir.exists(),
    "Choose a new backup directory; existing backups are never overwritten."
  );

  let pqc_keys = load_backup_pqc_keys(config, pqc_target)?;

  let _guard = match ControlLock::try_acquire(&config.lock_path, LockMode::Exclusive)? {
    LockOutcome::Acquired(guard) => guard,
    LockOutcome::Busy => anyhow::bail!("Another control or backup operation is active."),
  };
  ensure_lock_owned(runner, config).await?;

  let state = ControlState::load(&config.app_dir.join("state.json"))?;
  let env = compose_env(config, &state, None);

  let ps_out = run_checked(
    runner,
    &compose_spec(config, &env, ["ps", "-q", "--status", "running", "botge"]),
  )
  .await?;
  let container = ps_out.stdout.trim();
  ensure!(
    !container.is_empty(),
    "Botge must be running before this backup operation."
  );

  let inspect_cfg = run_checked(
    runner,
    &docker_spec(
      config,
      &env,
      ["inspect", "--format", "{{json .Config}}", container],
    ),
  )
  .await?;
  let cfg_json: Value = serde_json::from_str(&inspect_cfg.stdout)?;
  ensure!(
    data_dir_resolves_to_app_data(&cfg_json),
    "Backup requires /app/data as the running database directory. Botge was not stopped."
  );

  let inspect_img = run_checked(
    runner,
    &docker_spec(
      config,
      &env,
      ["inspect", "--format", "{{.Image}}", container],
    ),
  )
  .await?;
  let image = inspect_img.stdout.trim().to_owned();
  ensure!(
    !image.is_empty(),
    "Running botge container has empty image ID."
  );

  fs::create_dir_all(dest_dir)?;
  fs::set_permissions(dest_dir, fs::Permissions::from_mode(0o700))?;

  let stage_dir = create_user_stage_dir(runner, config, ".backup-stage-").await?;
  let staged_db = stage_dir.path().join("botge.redb");
  let body_result =
    backup_stop_copy_verify(runner, config, &env, container, &image, &staged_db).await;
  let timeout = config.wait_timeout_secs.to_string();
  let up_args = [
    "up",
    "-d",
    "--no-deps",
    "--wait",
    "--wait-timeout",
    &timeout,
    "botge",
  ];
  let restart_result = runner.run(&compose_spec(config, &env, up_args)).await;

  body_result?;
  let restart_out = restart_result?;
  ensure!(
    restart_out.is_success(),
    "Failed to restart botge after backup: {}",
    restart_out.stderr.trim()
  );

  if let Some((recipient, signer)) = pqc_keys {
    let enc_dest = dest_dir.join(crate::admin::pqc::PQC_BACKUP_PAYLOAD_FILE);
    let manifest = botge_pqc::seal_file(&staged_db, &enc_dest, &recipient, &signer)?;
    fs::set_permissions(&enc_dest, fs::Permissions::from_mode(0o600))?;
    let manifest_path = dest_dir.join(crate::admin::pqc::PQC_BACKUP_MANIFEST_FILE);
    crate::admin::pqc::write_pretty_json(&manifest_path, &manifest, 0o600)?;
    write_backup_metadata_entries(
      dest_dir,
      &image,
      &[
        (crate::admin::pqc::PQC_BACKUP_PAYLOAD_FILE, &enc_dest),
        (crate::admin::pqc::PQC_BACKUP_MANIFEST_FILE, &manifest_path),
      ],
    )?;
  } else {
    let db_dest = dest_dir.join("botge.redb");
    let _bytes = fs::copy(&staged_db, &db_dest)?;
    fs::set_permissions(&db_dest, fs::Permissions::from_mode(0o600))?;
    write_backup_metadata_entries(dest_dir, &image, &[("botge.redb", &db_dest)])?;
  }
  Ok(())
}

/// Loads backup recipient and signing keys before stopping `botge` when PQC mode is enabled.
///
/// # Errors
///
/// Returns an error if either key file is missing or malformed.
fn load_backup_pqc_keys(
  config: &InstanceConfig,
  pqc_target: Option<(&Path, Option<&Path>)>,
) -> Result<Option<(botge_pqc::HybridKemPublicKey, botge_pqc::HybridSigningKey)>> {
  let Some((config_dir, recipient_override)) = pqc_target else {
    return Ok(None);
  };
  let key_dir = crate::admin::pqc::root_key_dir(config_dir, &config.name);
  let recipient_file = recipient_override.map_or_else(
    || key_dir.join(crate::admin::pqc::KEM_PUBLIC_FILE),
    Path::to_path_buf,
  );
  let recipient = crate::admin::pqc::load_kem_public_key(&recipient_file)?;
  let signer =
    crate::admin::pqc::load_signing_key(&key_dir.join(crate::admin::pqc::SIG_SECRET_FILE))?;
  Ok(Some((recipient, signer)))
}

/// Optional key overrides for restoring a PQC-encrypted backup.
#[derive(Debug, Clone, Copy)]
pub struct PqcRestoreKeys<'a> {
  /// Host configuration directory holding `<instance>.pqc/`.
  pub config_dir: &'a Path,
  /// Optional override for the hybrid KEM secret key JSON path.
  pub kem_key: Option<&'a Path>,
  /// Optional override for the backup verifying key JSON path.
  pub signer_key: Option<&'a Path>,
}

/// Writes `image-id` and `SHA256SUMS` into `dest_dir` for the backed-up `db_dest`.
///
/// # Errors
///
/// Returns an error if hashing `db_dest` or writing metadata files fails.
#[cfg(test)]
fn write_backup_metadata(dest_dir: &Path, db_dest: &Path, image: &str) -> Result<()> {
  write_backup_metadata_entries(dest_dir, image, &[("botge.redb", db_dest)])
}

/// Writes `image-id` and `SHA256SUMS` covering every `(filename, path)` pair in `entries`.
///
/// # Errors
///
/// Returns an error if hashing or writing metadata files fails.
fn write_backup_metadata_entries(
  dest_dir: &Path,
  image: &str,
  entries: &[(&str, &Path)],
) -> Result<()> {
  let image_id_path = dest_dir.join("image-id");
  crate::write_atomic(&image_id_path, format!("{image}\n").as_bytes(), 0o600)?;
  let mut sums = String::new();
  for (name, path) in entries {
    let digest = sha256_file(path)?;
    let _ok = writeln!(sums, "{digest}  {name}");
  }
  crate::write_atomic(&dest_dir.join("SHA256SUMS"), sums.as_bytes(), 0o600)?;
  Ok(())
}

/// Stops `botge`, copies `botge.redb`, and verifies it offline in an isolated container.
///
/// # Errors
///
/// Returns an error if stopping, copying, or offline database verification fails.
async fn backup_stop_copy_verify(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
  env: &BTreeMap<String, String>,
  container: &str,
  image: &str,
  db_dest: &Path,
) -> Result<()> {
  let src = format!("{container}:/app/data/botge.redb");
  let dst = db_dest.display().to_string();
  let mount = format!(
    "type=bind,src={},dst=/backup.redb,readonly",
    db_dest.display()
  );
  run_all_checked(
    runner,
    &[
      compose_spec(config, env, ["stop", "--timeout", "60", "botge"]),
      docker_spec(config, env, ["cp", &src, &dst]),
      docker_spec(
        config,
        env,
        [
          "run",
          "--rm",
          "--network",
          "none",
          "--read-only",
          "--cap-drop",
          "ALL",
          "--user",
          "0:0",
          "--mount",
          &mount,
          "--entrypoint",
          "/app/botge",
          image,
          "--verify-database",
          "/backup.redb",
        ],
      ),
    ],
  )
  .await?;
  Ok(())
}

/// Verifies a backup directory's `SHA256SUMS` and restores `botge.redb` into `botge-data`.
///
/// # Errors
///
/// Returns an error if `SHA256SUMS` fails, `/app/data` preflight fails, the lock is busy, or
/// restoring/verifying/starting fails.
pub async fn run_restore(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
  backup_dir: &Path,
  start_after: bool,
) -> Result<()> {
  run_restore_inner(runner, config, backup_dir, start_after, None).await
}

/// Restores either a PQC-encrypted (`botge.redb.pqc`) or legacy plaintext backup directory.
///
/// # Errors
///
/// Returns an error if `SHA256SUMS`, PQC manifest verification, decryption, preflight, or
/// container verification/restart fails.
pub async fn run_restore_pqc(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
  backup_dir: &Path,
  start_after: bool,
  keys: PqcRestoreKeys<'_>,
) -> Result<()> {
  run_restore_inner(runner, config, backup_dir, start_after, Some(keys)).await
}

/// Shared restore implementation supporting legacy plaintext and PQC-encrypted backups.
///
/// # Errors
///
/// Returns an error if checksum/signature verification, decryption, preflight, or restore fails.
async fn run_restore_inner(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
  backup_dir: &Path,
  start_after: bool,
  pqc_cfg: Option<PqcRestoreKeys<'_>>,
) -> Result<()> {
  let sums_path = backup_dir.join("SHA256SUMS");
  let pqc_payload = backup_dir.join(crate::admin::pqc::PQC_BACKUP_PAYLOAD_FILE);
  let pqc_manifest_path = backup_dir.join(crate::admin::pqc::PQC_BACKUP_MANIFEST_FILE);
  let is_pqc = pqc_payload.is_file();

  let db_src = backup_dir.join("botge.redb");
  if is_pqc {
    ensure!(
      pqc_manifest_path.is_file(),
      "Missing PQC backup manifest: {}",
      pqc_manifest_path.display()
    );
    ensure!(
      sums_path.is_file(),
      "Missing SHA256SUMS: {}",
      sums_path.display()
    );
    let sums_text = fs::read_to_string(&sums_path)?;
    verify_sha256sums(
      &sums_text,
      crate::admin::pqc::PQC_BACKUP_PAYLOAD_FILE,
      &sha256_file(&pqc_payload)?,
    )?;
    verify_sha256sums(
      &sums_text,
      crate::admin::pqc::PQC_BACKUP_MANIFEST_FILE,
      &sha256_file(&pqc_manifest_path)?,
    )?;
  } else {
    ensure!(
      db_src.is_file(),
      "Missing backup database: {}",
      db_src.display()
    );
    ensure!(
      sums_path.is_file(),
      "Missing SHA256SUMS: {}",
      sums_path.display()
    );
    let sums_text = fs::read_to_string(&sums_path)?;
    let actual_hex = sha256_file(&db_src)?;
    verify_sha256sums(&sums_text, "botge.redb", &actual_hex)?;
  }

  let _guard = match ControlLock::try_acquire(&config.lock_path, LockMode::Exclusive)? {
    LockOutcome::Acquired(guard) => guard,
    LockOutcome::Busy => anyhow::bail!("Another control operation is active."),
  };
  ensure_lock_owned(runner, config).await?;

  let state = ControlState::load(&config.app_dir.join("state.json"))?;
  let env = compose_env(config, &state, None);

  let cfg_out = run_checked(
    runner,
    &compose_spec(config, &env, ["config", "--format", "json"]),
  )
  .await?;
  let cfg_json: Value = serde_json::from_str(&cfg_out.stdout)?;
  let botge_svc = cfg_json
    .get("services")
    .and_then(|services| services.get("botge"))
    .context("Compose config missing services.botge.")?;
  ensure!(
    data_dir_resolves_to_app_data(botge_svc),
    "Restore requires the configured database directory to be /app/data."
  );

  let stage_dir = create_user_stage_dir(runner, config, ".restore-stage-").await?;
  let staged_db = stage_dir.path().join("botge.redb");
  if is_pqc {
    let keys = pqc_cfg.context("PQC backup restore requires instance key configuration.")?;
    let key_dir = crate::admin::pqc::root_key_dir(keys.config_dir, &config.name);
    let kem_file = keys.kem_key.map_or_else(
      || key_dir.join(crate::admin::pqc::KEM_SECRET_FILE),
      Path::to_path_buf,
    );
    let signer_file = keys.signer_key.map_or_else(
      || key_dir.join(crate::admin::pqc::SIG_PUBLIC_FILE),
      Path::to_path_buf,
    );
    let kem_sk = crate::admin::pqc::load_kem_secret_key(&kem_file)?;
    let signer_vk = crate::admin::pqc::load_verifying_key(&signer_file)?;
    let trust_store = botge_pqc::PinnedTrustStore::single(signer_vk)?;
    let manifest_raw = fs::read_to_string(&pqc_manifest_path)?;
    let manifest: botge_pqc::EnvelopeManifest =
      serde_json::from_str(&manifest_raw).context("Invalid PQC backup manifest JSON.")?;
    botge_pqc::open_file(&pqc_payload, &staged_db, &manifest, &kem_sk, &trust_store)?;
  } else {
    let _bytes = fs::copy(&db_src, &staged_db)?;
  }
  fs::set_permissions(&staged_db, fs::Permissions::from_mode(0o600))?;
  crate::admin::chown_user_recursive(runner, config, stage_dir.path()).await?;

  restore_volume_and_verify(runner, config, &env, &staged_db, start_after).await?;

  if start_after {
    start_botge(runner, config, &env).await?;
  }
  Ok(())
}

/// Path of the one previous database a restore keeps beside the live `botge.redb`.
pub const PRE_RESTORE_DB: &str = "/app/data/botge.redb.pre-restore";

/// Installs `/restore.redb` beside the live database, keeps the old one as
/// [`PRE_RESTORE_DB`], then renames the new file into place.
///
/// The marker `.botge.redb.restore-moved`
/// says `live` once the old database is aside, or `none` when there was none; without the marker
/// nothing was moved, so [`PUT_BACK_SCRIPT`] has nothing to undo.
const INSTALL_SCRIPT: &str = "rm -f /app/data/.botge.redb.restore-moved
install -m 0600 -o 1000 -g 1000 /restore.redb /app/data/.botge.redb.restore
if [ -e /app/data/botge.redb ]; then
  mv -f /app/data/botge.redb /app/data/botge.redb.pre-restore
  echo live > /app/data/.botge.redb.restore-moved
else
  echo none > /app/data/.botge.redb.restore-moved
fi
mv -f /app/data/.botge.redb.restore /app/data/botge.redb";

/// Undoes a failed [`INSTALL_SCRIPT`]: moves [`PRE_RESTORE_DB`] back over the restored copy, or
/// removes the restored copy when there was no database before. Safe to run more than once.
const PUT_BACK_SCRIPT: &str = "rm -f /app/data/.botge.redb.restore
if [ ! -e /app/data/.botge.redb.restore-moved ]; then exit 0; fi
if [ \"$(cat /app/data/.botge.redb.restore-moved)\" = live ]; then
  mv -f /app/data/botge.redb.pre-restore /app/data/botge.redb
else
  rm -f /app/data/botge.redb
fi
rm -f /app/data/.botge.redb.restore-moved";

/// Verifies `staged_db` before anything live changes, then stops `botge`, keeps the current
/// database as [`PRE_RESTORE_DB`], installs `staged_db` as UID/GID 1000, and verifies it again.
///
/// If installing or that second check fails, the previous database is put back (and started
/// again when `start_after` is set), so a retry never sees the rejected copy as the live one.
///
/// # Errors
///
/// Returns an error if the staged database fails verification (the bot keeps running and the
/// live database is untouched), or if stopping, installing, verifying the installed copy, or
/// putting the previous database back fails.
async fn restore_volume_and_verify(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
  env: &BTreeMap<String, String>,
  staged_db: &Path,
  start_after: bool,
) -> Result<()> {
  let volume = format!("{}:/restore.redb:ro", staged_db.display());
  run_checked(
    runner,
    &compose_spec(
      config,
      env,
      [
        "run",
        "--rm",
        "--no-deps",
        "-T",
        "--user",
        "0:0",
        "--volume",
        &volume,
        "--entrypoint",
        "/app/botge",
        "botge",
        "--verify-database",
        "/restore.redb",
      ],
    ),
  )
  .await
  .context("The backup failed verification. Botge and its live database were not changed.")?;
  run_checked(
    runner,
    &compose_spec(config, env, ["stop", "--timeout", "60", "botge"]),
  )
  .await?;
  let installed = install_and_verify(runner, config, env, &volume).await;
  let Err(error) = installed else {
    return Ok(());
  };
  run_checked(runner, &root_script(config, env, None, PUT_BACK_SCRIPT))
    .await
    .with_context(|| {
      format!(
        "{error:#}. Putting the previous database back failed too; it is {PRE_RESTORE_DB} and \
         Botge is stopped."
      )
    })?;
  if start_after {
    start_botge(runner, config, env).await.with_context(|| {
      format!("{error:#}. The previous database was put back, but Botge did not start.")
    })?;
    return Err(error.context("The previous database was put back and Botge was started again."));
  }
  Err(error.context("The previous database was put back. Botge is stopped."))
}

/// Installs the mounted backup over the live database and verifies the installed copy.
///
/// # Errors
///
/// Returns an error if the install script or the installed copy's verification fails.
async fn install_and_verify(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
  env: &BTreeMap<String, String>,
  volume: &str,
) -> Result<()> {
  run_checked(
    runner,
    &root_script(config, env, Some(volume), INSTALL_SCRIPT),
  )
  .await
  .context("Installing the backup failed.")?;
  run_checked(
    runner,
    &compose_spec(
      config,
      env,
      [
        "run",
        "--rm",
        "--no-deps",
        "-T",
        "--user",
        "1000:1000",
        "--entrypoint",
        "sh",
        "botge",
        "-ec",
        VERIFY_SCRIPT,
      ],
    ),
  )
  .await
  .context("The restored database failed verification.")?;
  Ok(())
}

/// Verifies the installed database and, once it passes, removes the install marker, which only
/// [`PUT_BACK_SCRIPT`] needs. A marker that cannot be removed is left for the next install.
const VERIFY_SCRIPT: &str = "/app/botge --verify-database /app/data/botge.redb
rm -f /app/data/.botge.redb.restore-moved || true";

/// A `compose run` of `script` in the `botge` image as root, optionally with `volume` mounted.
fn root_script(
  config: &InstanceConfig,
  env: &BTreeMap<String, String>,
  volume: Option<&str>,
  script: &str,
) -> CommandSpec {
  let mut args = vec!["run", "--rm", "--no-deps", "-T", "--user", "0:0"];
  if let Some(volume) = volume {
    args.extend(["--volume", volume]);
  }
  args.extend(["--entrypoint", "sh", "botge", "-ec", script]);
  compose_spec(config, env, args)
}

/// Starts `botge` and waits for it to become healthy.
///
/// # Errors
///
/// Returns an error if `compose up` fails or `botge` does not become healthy in time.
async fn start_botge(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
  env: &BTreeMap<String, String>,
) -> Result<()> {
  let timeout = config.wait_timeout_secs.to_string();
  run_checked(
    runner,
    &compose_spec(
      config,
      env,
      [
        "up",
        "-d",
        "--no-deps",
        "--wait",
        "--wait-timeout",
        &timeout,
        "botge",
      ],
    ),
  )
  .await?;
  Ok(())
}

/// Builds a rootless `docker compose` [`CommandSpec`] with instance overlays.
fn compose_spec<I, S>(
  config: &InstanceConfig,
  env: &BTreeMap<String, String>,
  sub_args: I,
) -> CommandSpec
where
  I: IntoIterator<Item = S>,
  S: AsRef<str>,
{
  let mut args = vec!["compose".to_owned()];
  for file in compose_files(config) {
    args.push("-f".to_owned());
    args.push(file.display().to_string());
  }
  for arg in sub_args {
    args.push(arg.as_ref().to_owned());
  }
  runuser_docker_spec(config, env, args)
}

/// Builds a rootless `docker` [`CommandSpec`].
fn docker_spec<I, S>(
  config: &InstanceConfig,
  env: &BTreeMap<String, String>,
  args: I,
) -> CommandSpec
where
  I: IntoIterator<Item = S>,
  S: AsRef<str>,
{
  let docker_args = args
    .into_iter()
    .map(|arg| arg.as_ref().to_owned())
    .collect();
  runuser_docker_spec(config, env, docker_args)
}

#[cfg(test)]
#[path = "backup_tests.rs"]
mod tests;
