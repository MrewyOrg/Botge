//! Verified legacy data directory import (`import-data`).

use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use serde_json::Value;

use crate::{
  admin::{
    chown_user_recursive, copy_dir_all, create_user_stage_dir, data_dir_resolves_to_app_data,
    ensure_lock_owned, ensure_root, rootless_env, runuser_docker_spec,
  },
  compose::compose_files,
  config::InstanceConfig,
  lock::{ControlLock, LockMode, LockOutcome},
  runner::{CommandRunner, CommandSpec, SysEnv, run_all_checked, run_checked},
};

/// POSIX shell script executed inside a one-shot `botge` container to verify and extract imported data.
const CONTAINER_IMPORT_SCRIPT: &str = r#"
case "${BOTGE_DATA_DIR-data}" in
  /app/data | /app/data/) ;;
  data | data/ | ./data | ./data/)
    test "$PWD" = /app || {
      echo "Import requires the image working directory to be /app." >&2
      exit 1
    }
    ;;
  *) echo "Import requires the runtime database directory to be /app/data." >&2; exit 1 ;;
esac
existing="$(find /app/data -mindepth 1 ! -path /app/data/tmp -print -quit)"
if [ -n "$existing" ] || [ -L /app/data/tmp ] \
  || { [ -e /app/data/tmp ] && [ ! -d /app/data/tmp ]; }; then
  echo "Destination data volume is not empty. Import cancelled." >&2
  exit 1
fi
cp -a /import_src/. /app/data/
chown -R 1000:1000 /app/data
chmod -R u=rwX,go= /app/data
"#;

/// Imports an existing `data/` folder into `config`'s `botge-data` volume as UID/GID `1000`.
///
/// # Errors
///
/// Returns an error if not root, `source_dir` is missing, UID mismatches, `/app/data` preflight
/// fails, the lock is busy, or container import fails.
pub async fn run_import_data(
  runner: &impl CommandRunner,
  env: &impl SysEnv,
  config: &InstanceConfig,
  source_dir: &Path,
) -> Result<()> {
  ensure_root(env).await?;
  ensure!(
    source_dir.is_dir(),
    "Source data directory does not exist: {}",
    source_dir.display()
  );

  let uid_out = runner
    .run(&CommandSpec::new("id").args(["-u", &config.user]))
    .await?;
  ensure!(
    uid_out.is_success(),
    "Control user {} does not exist.",
    config.user
  );
  let actual_uid = uid_out
    .stdout
    .trim()
    .parse::<u32>()
    .context("Invalid UID from id -u.")?;
  ensure!(
    actual_uid == config.uid,
    "Control account UID ({actual_uid}) does not match config ({}).",
    config.uid
  );

  let _guard = match ControlLock::try_acquire(&config.lock_path, LockMode::Exclusive)? {
    LockOutcome::Acquired(guard) => guard,
    LockOutcome::Busy => anyhow::bail!("Another control operation is running."),
  };
  ensure_lock_owned(runner, config).await?;

  let rootless = rootless_env(config);
  let mut base_args = vec!["compose".to_owned()];
  for file in compose_files(config) {
    base_args.push("-f".to_owned());
    base_args.push(file.display().to_string());
  }

  let mut cfg_args = base_args.clone();
  cfg_args.extend([
    "config".to_owned(),
    "--format".to_owned(),
    "json".to_owned(),
  ]);
  let cfg_spec = runuser_docker_spec(config, &rootless, cfg_args);
  let cfg_out = run_checked(runner, &cfg_spec).await?;

  let parsed: Value = serde_json::from_str(&cfg_out.stdout)?;
  let svc = parsed
    .get("services")
    .and_then(|services| services.get("botge"))
    .context("Compose config missing services.botge.")?;
  ensure!(
    data_dir_resolves_to_app_data(svc),
    "Import requires the configured database directory to be /app/data. Botge was not stopped."
  );

  let stage_dir = create_user_stage_dir(runner, config, ".import-stage-").await?;
  copy_dir_all(source_dir, stage_dir.path())?;
  chown_user_recursive(runner, config, stage_dir.path()).await?;

  let mut stop_args = base_args.clone();
  stop_args.extend(["stop".to_owned(), "botge".to_owned()]);
  let stop_spec = runuser_docker_spec(config, &rootless, stop_args);

  let mount = format!(
    "type=bind,src={},dst=/import_src,readonly",
    stage_dir.path().display()
  );
  let mut run_args = base_args;
  run_args.extend([
    "run".to_owned(),
    "--rm".to_owned(),
    "--no-deps".to_owned(),
    "-T".to_owned(),
    "--user".to_owned(),
    "0:0".to_owned(),
    "--mount".to_owned(),
    mount,
    "--entrypoint".to_owned(),
    "sh".to_owned(),
    "botge".to_owned(),
    "-ec".to_owned(),
    CONTAINER_IMPORT_SCRIPT.to_owned(),
  ]);
  let run_spec = runuser_docker_spec(config, &rootless, run_args);
  run_all_checked(runner, &[stop_spec, run_spec]).await?;
  Ok(())
}

#[cfg(test)]
#[path = "import_tests.rs"]
mod tests;
