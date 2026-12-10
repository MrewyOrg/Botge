//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use std::{assert_matches, fs, os::unix::fs::PermissionsExt as _};

use anyhow::Result;
use tempfile::tempdir;

use super::{disable_stack, enable_stack, stop_stack_containers, sync_stack_files};
use crate::{InstanceName, Stack, compose::tests::MockRunner, config::InstanceConfig};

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

  assert_eq!(fs::read_to_string(&env_path)?, "DISCORD_TOKEN=secret\n");
  assert_eq!(fs::read_to_string(&botge_cfg)?, "{\"custom\":true}\n");
  assert_eq!(fs::read_to_string(&override_path)?, "services: {}\n");

  runner.push_ok(""); // compose rm --stop --force quantum
  let disabled = disable_stack(&runner, &config_path, Stack::Quantum).await?;
  assert_eq!(disabled.stacks, vec![]);
  // Idempotent second disable.
  let disabled_again = disable_stack(&runner, &config_path, Stack::Quantum).await?;
  assert_eq!(disabled_again.stacks, vec![]);

  // Missing config and invalid app_dir return errors.
  assert_matches!(
    enable_stack(&dir.path().join("missing.toml"), Stack::Activity),
    Err(_)
  );
  assert_matches!(
    disable_stack(&runner, &dir.path().join("missing.toml"), Stack::Activity).await,
    Err(_)
  );
  let file_as_dir = dir.path().join("file");
  fs::write(&file_as_dir, b"x")?;
  cfg.app_dir = file_as_dir;
  assert_matches!(sync_stack_files(&cfg), Err(_));

  let app_dir2 = dir.path().join("app2");
  fs::create_dir_all(&app_dir2)?;
  fs::write(app_dir2.join("nginx"), b"not-a-dir")?;
  cfg.app_dir = app_dir2;
  assert_matches!(sync_stack_files(&cfg), Err(_));

  // compose.yaml as a directory triggers write_atomic error in sync_stack_files, enable_stack, and disable_stack.
  let app_dir3 = dir.path().join("app3");
  fs::create_dir_all(app_dir3.join("compose.yaml"))?;
  cfg.app_dir = app_dir3;
  cfg.save_atomic(&config_path)?;
  assert_matches!(enable_stack(&config_path, Stack::Activity), Err(_));
  assert_matches!(
    disable_stack(&runner, &config_path, Stack::Activity).await,
    Err(_)
  );

  // Symlinked nginx directory is rejected.
  let app_dir4 = dir.path().join("app4");
  let sym_target = dir.path().join("sym_target");
  fs::create_dir_all(&app_dir4)?;
  fs::create_dir_all(&sym_target)?;
  std::os::unix::fs::symlink(&sym_target, app_dir4.join("nginx"))?;
  cfg.app_dir = app_dir4;
  assert_matches!(sync_stack_files(&cfg), Err(_));

  // Read-only config directory triggers save_atomic error in enable_stack and disable_stack.
  let ro_dir = dir.path().join("ro_cfg");
  fs::create_dir_all(&ro_dir)?;
  let ro_cfg_path = ro_dir.join("botge.toml");
  cfg.app_dir = dir.path().join("app");
  cfg.stacks = vec![Stack::Activity];
  cfg.save_atomic(&ro_cfg_path)?;
  fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o555))?;
  assert_matches!(enable_stack(&ro_cfg_path, Stack::Quantum), Err(_));
  assert_matches!(
    disable_stack(&runner, &ro_cfg_path, Stack::Activity).await,
    Err(_)
  );
  fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o755))?;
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
  assert_matches!(
    stop_stack_containers(&runner, &cfg, Stack::Quantum).await,
    Err(_)
  );
  Ok(())
}
