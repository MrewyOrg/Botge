//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use std::{fs, os::unix::fs::PermissionsExt as _};

use anyhow::Result;
use tempfile::tempdir;

use super::{disable_stack, enable_stack, ensure_secret, stop_stack_containers, sync_stack_files};
use crate::{
  InstanceName, Stack,
  compose::tests::{MockRunner, assert_err_contains},
  config::InstanceConfig,
};

#[tokio::test]
async fn enable_disable_and_sync_preserve_operator_files() -> Result<()> {
  let dir = tempdir()?;
  let runner = MockRunner::default();
  let config_path = dir.path().join("botge.toml");
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.app_dir = dir.path().join("app");
  cfg.home_dir = dir.path().to_path_buf();
  cfg.save_atomic(&config_path)?;

  let written = sync_stack_files(&cfg)?;
  assert_eq!(written.len(), 4);
  let env_path = cfg.app_dir.join(".env");
  let botge_cfg = cfg.app_dir.join("botge.config.json");
  let override_path = cfg.app_dir.join("compose.override.yaml");
  assert_eq!(fs::metadata(&env_path)?.permissions().mode() & 0o777, 0o600);

  fs::write(&env_path, "DISCORD_TOKEN=secret\n")?;
  fs::write(&botge_cfg, "{\"custom\":true}\n")?;
  fs::write(&override_path, "services: {}\n")?;

  let enabled = enable_stack(&config_path, Stack::Quantum)?;
  assert_eq!(enabled.stacks, vec![Stack::Quantum]);
  assert!(cfg.app_dir.join("compose.quantum.yaml").is_file());
  // Idempotent second enable.
  let enabled_again = enable_stack(&config_path, Stack::Quantum)?;
  assert_eq!(enabled_again.stacks, vec![Stack::Quantum]);

  // The operator's `.env` lines stay; enabling only adds the sidecar secret.
  let env_text = fs::read_to_string(&env_path)?;
  assert!(env_text.starts_with("DISCORD_TOKEN=secret\nBOTGE_QUANTUM_SECRET="));
  assert_eq!(env_text.lines().count(), 2);
  assert_eq!(fs::read_to_string(&botge_cfg)?, "{\"custom\":true}\n");
  assert_eq!(fs::read_to_string(&override_path)?, "services: {}\n");

  runner.push_ok(""); // compose rm --stop --force quantum
  let disabled = disable_stack(&runner, &config_path, Stack::Quantum).await?;
  assert_eq!(disabled.stacks, vec![]);
  // Idempotent second disable.
  let disabled_again = disable_stack(&runner, &config_path, Stack::Quantum).await?;
  assert_eq!(disabled_again.stacks, vec![]);

  // Missing config and invalid app_dir return errors.
  assert_err_contains(
    enable_stack(&dir.path().join("missing.toml"), Stack::Activity),
    "Failed to read instance config",
  );
  assert_err_contains(
    disable_stack(&runner, &dir.path().join("missing.toml"), Stack::Activity).await,
    "Failed to read instance config",
  );
  let file_as_dir = dir.path().join("file");
  fs::write(&file_as_dir, b"x")?;
  cfg.app_dir = file_as_dir;
  assert_err_contains(sync_stack_files(&cfg), "File exists");

  let app_dir2 = dir.path().join("app2");
  fs::create_dir_all(&app_dir2)?;
  fs::write(app_dir2.join("nginx"), b"not-a-dir")?;
  cfg.app_dir = app_dir2;
  assert_err_contains(sync_stack_files(&cfg), "File exists");

  // compose.yaml as a directory triggers write_atomic error in sync_stack_files, enable_stack, and disable_stack.
  let app_dir3 = dir.path().join("app3");
  fs::create_dir_all(app_dir3.join("compose.yaml"))?;
  cfg.app_dir = app_dir3;
  cfg.save_atomic(&config_path)?;
  assert_err_contains(enable_stack(&config_path, Stack::Activity), "directory");
  assert_err_contains(
    disable_stack(&runner, &config_path, Stack::Activity).await,
    "directory",
  );

  // Symlinked nginx directory is rejected.
  let app_dir4 = dir.path().join("app4");
  let sym_target = dir.path().join("sym_target");
  fs::create_dir_all(&app_dir4)?;
  fs::create_dir_all(&sym_target)?;
  std::os::unix::fs::symlink(&sym_target, app_dir4.join("nginx"))?;
  cfg.app_dir = app_dir4;
  assert_err_contains(sync_stack_files(&cfg), "symlink");

  // Read-only config directory triggers save_atomic error in enable_stack and disable_stack.
  let ro_dir = dir.path().join("ro_cfg");
  fs::create_dir_all(&ro_dir)?;
  let ro_cfg_path = ro_dir.join("botge.toml");
  cfg.app_dir = dir.path().join("app");
  cfg.stacks = vec![Stack::Activity];
  cfg.save_atomic(&ro_cfg_path)?;
  fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o555))?;
  assert_err_contains(
    enable_stack(&ro_cfg_path, Stack::Quantum),
    "Permission denied",
  );
  assert_err_contains(
    disable_stack(&runner, &ro_cfg_path, Stack::Activity).await,
    "Permission denied",
  );
  fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o755))?;
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn disabling_a_sidecar_stack_stops_and_removes_its_containers() -> Result<()> {
  let dir = tempdir()?;
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![Stack::Quantum]);
  cfg.app_dir = dir.path().to_path_buf();
  let runner = MockRunner::default();

  runner.push_ok("");
  stop_stack_containers(&runner, &cfg, Stack::Quantum).await?;
  let calls = runner.recorded();
  let rm = calls
    .first()
    .map_or_else(Vec::new, |spec| spec.args.clone());
  assert_eq!(calls.len(), 1);
  assert!(rm.starts_with(&["-u".to_owned(), "botge".to_owned(), "--".to_owned()]));
  assert!(
    rm.contains(
      &cfg
        .app_dir
        .join("compose.quantum.yaml")
        .display()
        .to_string()
    )
  );
  assert!(rm.ends_with(&[
    "rm".to_owned(),
    "--stop".to_owned(),
    "--force".to_owned(),
    "quantum".to_owned()
  ]));

  // A stack that is not enabled, or runs no container of its own, needs no command.
  stop_stack_containers(&runner, &cfg, Stack::Chemistry).await?;
  cfg.stacks.push(Stack::Activity);
  stop_stack_containers(&runner, &cfg, Stack::Activity).await?;
  assert_eq!(runner.recorded().len(), 1);

  // A failed stop keeps the stack enabled and says so; so does an unreadable state file.
  runner.push_err_code(1, "daemon down");
  let error = stop_stack_containers(&runner, &cfg, Stack::Quantum)
    .await
    .err()
    .map(|error| error.to_string());
  assert_eq!(
    error.as_deref(),
    Some("Could not stop the quantum containers; the stack stays enabled.")
  );
  fs::write(cfg.app_dir.join("state.json"), "{bad")?;
  assert_err_contains(
    stop_stack_containers(&runner, &cfg, Stack::Quantum).await,
    "Failed to parse state file",
  );
  runner.assert_drained();
  Ok(())
}

#[test]
fn enabling_a_sidecar_stack_gives_it_a_secret_once() -> Result<()> {
  let dir = tempdir()?;
  let mut config = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  config.app_dir = dir.path().join("app");
  let config_path = dir.path().join("botge.json");
  config.save_atomic(&config_path)?;
  let env_path = config.app_dir.join(".env");
  let secret = |name: &str| -> Result<Vec<String>> {
    let prefix = format!("{name}=");
    Ok(
      fs::read_to_string(&env_path)?
        .lines()
        .filter_map(|line| line.strip_prefix(&prefix).map(str::to_owned))
        .collect(),
    )
  };

  let _config = enable_stack(&config_path, Stack::Quantum)?;
  let first = secret("BOTGE_QUANTUM_SECRET")?;
  assert_eq!(first.len(), 1);
  assert!(first.iter().all(|value| value.len() == 64));
  assert_eq!(fs::metadata(&env_path)?.permissions().mode() & 0o777, 0o600);
  // Enabling again keeps the secret; the Activity stack needs none.
  let _config = enable_stack(&config_path, Stack::Quantum)?;
  let _config = enable_stack(&config_path, Stack::Activity)?;
  assert_eq!(secret("BOTGE_QUANTUM_SECRET")?, first);
  assert_eq!(secret("BOTGE_CHEMISTRY_SECRET")?, Vec::<String>::new());
  let _config = enable_stack(&config_path, Stack::Analysis)?;
  assert_eq!(secret("BOTGE_ANALYSIS_SECRET")?.len(), 1);
  let _config = enable_stack(&config_path, Stack::Orbital)?;
  assert_eq!(secret("BOTGE_ORBITAL_SECRET")?.len(), 1);
  assert_eq!(
    super::stack_service(Stack::Orbital),
    Some(crate::DeployService::Orbital)
  );

  // A blank assignment is replaced; an operator's own value is kept.
  fs::write(&env_path, "# notes\nBOTGE_CHEMISTRY_SECRET=\nOTHER=1\n")?;
  ensure_secret(&env_path, "BOTGE_CHEMISTRY_SECRET")?;
  let text = fs::read_to_string(&env_path)?;
  assert!(text.starts_with("# notes\nOTHER=1\nBOTGE_CHEMISTRY_SECRET="));
  assert_eq!(secret("BOTGE_CHEMISTRY_SECRET")?.len(), 1);
  fs::write(&env_path, "BOTGE_CHEMISTRY_SECRET=mine\n")?;
  ensure_secret(&env_path, "BOTGE_CHEMISTRY_SECRET")?;
  assert_eq!(
    fs::read_to_string(&env_path)?,
    "BOTGE_CHEMISTRY_SECRET=mine\n"
  );
  assert_err_contains(ensure_secret(&dir.path().join("missing"), "X"), "read");
  Ok(())
}
