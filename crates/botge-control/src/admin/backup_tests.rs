//! Unit tests for offline `redb` backup and restore operations.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use std::{
  fs,
  os::unix::fs::PermissionsExt as _,
  path::{Path, PathBuf},
};

use anyhow::Result;
use sha2::{Digest as _, Sha256};
use tempfile::tempdir;

use super::{INSTALL_SCRIPT, PUT_BACK_SCRIPT, VERIFY_SCRIPT, run_backup, run_restore};
use crate::{
  InstanceName,
  compose::tests::{MockRunner, assert_err_contains},
  config::InstanceConfig,
  lock::{ControlLock, LockMode},
  runner::{CommandOutput, CommandRunner, CommandSpec},
};

/// Mock runner that writes a synthetic `botge.redb` when `docker cp` is invoked.
struct BackupCpRunner {
  /// Inner scripted runner.
  inner: MockRunner,
}

impl CommandRunner for BackupCpRunner {
  fn run(&self, spec: &CommandSpec) -> impl Future<Output = Result<CommandOutput>> + Send {
    if spec.program == "runuser"
      && let Some(cp_pos) = spec.args.iter().position(|arg| arg == "cp")
      && let Some(dest) = spec.args.get(cp_pos + 2)
    {
      let _write = fs::write(dest, b"redb-backup-bytes");
    }
    self.inner.run(spec)
  }
}

fn test_cfg(dir: &Path) -> Result<InstanceConfig> {
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.app_dir = dir.to_path_buf();
  cfg.home_dir = dir.to_path_buf();
  cfg.lock_path = dir.join("botge.lock");
  Ok(cfg)
}

fn seed_backup_dir(dir: &Path, name: &str, bytes: &[u8]) -> Result<PathBuf> {
  let bdir = dir.join(name);
  fs::create_dir_all(&bdir)?;
  fs::write(bdir.join("botge.redb"), bytes)?;
  let digest = hex::encode(Sha256::digest(bytes));
  fs::write(bdir.join("SHA256SUMS"), format!("{digest}  botge.redb\n"))?;
  Ok(bdir)
}

fn queue_compose_config_ok(runner: &MockRunner) {
  runner.push_ok(""); // chown -h lock
  runner.push_ok(r#"{"services":{"botge":{"working_dir":"/app","environment":{}}}}"#);
}

#[tokio::test]
async fn backup_rejects_existing_dest_busy_lock_and_bad_data_dir() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_cfg(dir.path())?;
  let runner = MockRunner::default();

  let existing = dir.path().join("existing");
  fs::create_dir_all(&existing)?;
  assert_err_contains(
    run_backup(&runner, &cfg, &existing).await,
    "existing backups",
  );

  let held = ControlLock::try_acquire(&cfg.lock_path, LockMode::Exclusive)?;
  assert_err_contains(
    run_backup(&runner, &cfg, &dir.path().join("b1")).await,
    "Another control or backup operation is active",
  );
  drop(held);

  let bad_dir = dir.path().join("b_bad");
  runner.push_ok(""); // chown -h lock
  runner.push_ok("cid1\n");
  runner.push_ok(r#"{"WorkingDir":"/custom","Env":["BOTGE_DATA_DIR=/tmp/x"]}"#);
  assert_err_contains(run_backup(&runner, &cfg, &bad_dir).await, "/app/data");
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn backup_restarts_container_even_when_copy_fails_and_records_ok_modes() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_cfg(dir.path())?;
  let runner = MockRunner::default();

  let fail_dir = dir.path().join("b_fail");
  runner.push_ok(""); // chown -h lock
  runner.push_ok("cid1\n");
  runner.push_ok(r#"{"WorkingDir":"/app","Env":["BOTGE_DATA_DIR=data"]}"#);
  runner.push_ok("sha256:img\n");
  runner.push_ok(""); // chown -R stage_dir
  runner.push_ok(""); // stop
  runner.push_err_code(1, "cp failed"); // cp
  runner.push_ok(""); // unconditional restart (up -d)
  assert_err_contains(run_backup(&runner, &cfg, &fail_dir).await, "cp failed");
  assert!(
    runner
      .recorded()
      .iter()
      .any(|spec| spec.args.contains(&"up".to_owned()))
  );
  runner.assert_drained();

  let cp_runner = BackupCpRunner {
    inner: MockRunner::default(),
  };
  let ok_dir = dir.path().join("b_ok");
  cp_runner.inner.push_ok(""); // chown -h lock
  cp_runner.inner.push_ok("cid1\n");
  cp_runner
    .inner
    .push_ok(r#"{"WorkingDir":"/app","Env":["BOTGE_DATA_DIR=/app/data"]}"#);
  cp_runner.inner.push_ok("sha256:img123\n");
  cp_runner.inner.push_ok(""); // chown -R stage_dir
  cp_runner.inner.push_ok(""); // stop
  cp_runner.inner.push_ok(""); // cp
  cp_runner.inner.push_ok(""); // verify
  cp_runner.inner.push_ok(""); // up -d
  run_backup(&cp_runner, &cfg, &ok_dir).await?;
  assert_eq!(fs::metadata(&ok_dir)?.permissions().mode() & 0o777, 0o700);
  assert_eq!(
    fs::metadata(ok_dir.join("SHA256SUMS"))?
      .permissions()
      .mode()
      & 0o777,
    0o600
  );
  assert_eq!(
    fs::read_to_string(ok_dir.join("image-id"))?,
    "sha256:img123\n"
  );
  cp_runner.inner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn backup_reports_empty_container_verify_error_and_restart_failures() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_cfg(dir.path())?;
  let runner = MockRunner::default();

  runner.push_ok(""); // chown -h lock
  runner.push_ok(""); // empty `ps -q`
  assert_err_contains(
    run_backup(&runner, &cfg, &dir.path().join("b_no_cid")).await,
    "must be running",
  );
  runner.assert_drained();

  let cp_runner = BackupCpRunner {
    inner: MockRunner::default(),
  };
  cp_runner.inner.push_ok(""); // chown -h lock
  cp_runner.inner.push_ok("cid1\n");
  cp_runner
    .inner
    .push_ok(r#"{"WorkingDir":"/app","Env":["BOTGE_DATA_DIR=/app/data"]}"#);
  cp_runner.inner.push_ok("sha256:img123\n");
  cp_runner.inner.push_ok(""); // chown -R stage_dir
  cp_runner.inner.push_ok(""); // stop
  cp_runner.inner.push_ok(""); // cp
  cp_runner.inner.push_err_code(1, "verify fail"); // verify
  cp_runner.inner.push_ok(""); // restart
  assert_err_contains(
    run_backup(&cp_runner, &cfg, &dir.path().join("b_verify_err")).await,
    "verify fail",
  );
  cp_runner.inner.assert_drained();

  cp_runner.inner.push_ok(""); // chown -h lock
  cp_runner.inner.push_ok("cid1\n");
  cp_runner
    .inner
    .push_ok(r#"{"WorkingDir":"/app","Env":["BOTGE_DATA_DIR=/app/data"]}"#);
  cp_runner.inner.push_ok("sha256:img123\n");
  cp_runner.inner.push_ok(""); // chown -R stage_dir
  cp_runner.inner.push_ok(""); // stop
  cp_runner.inner.push_ok(""); // cp
  cp_runner.inner.push_ok(""); // verify
  cp_runner.inner.push_err_code(1, "start fail"); // restart fail
  assert_err_contains(
    run_backup(&cp_runner, &cfg, &dir.path().join("b_start_err")).await,
    "start fail",
  );
  cp_runner.inner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn restore_validates_checksum_and_runs_with_or_without_restart() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_cfg(dir.path())?;
  let runner = MockRunner::default();

  let bdir = dir.path().join("backup");
  fs::create_dir_all(&bdir)?;
  let db = bdir.join("botge.redb");
  fs::write(&db, b"redb-bytes")?;
  let digest = hex::encode(Sha256::digest(b"redb-bytes"));
  fs::write(
    bdir.join("SHA256SUMS"),
    format!("{}  botge.redb\n", "0".repeat(64)),
  )?;
  assert_err_contains(run_restore(&runner, &cfg, &bdir, false).await, "mismatch");

  fs::write(bdir.join("SHA256SUMS"), format!("{digest}  botge.redb\n"))?;
  fs::set_permissions(&bdir, fs::Permissions::from_mode(0o700))?;
  queue_compose_config_ok(&runner);
  runner.push_ok(""); // chown -R stage_dir
  runner.push_ok(""); // chown -R staged_db
  runner.push_ok(""); // verify staged copy
  runner.push_ok(""); // stop
  runner.push_ok(""); // run install
  runner.push_ok(""); // run verify
  runner.push_ok(""); // up -d
  run_restore(&runner, &cfg, &bdir, true).await?;

  queue_compose_config_ok(&runner);
  runner.push_ok(""); // chown -R stage_dir
  runner.push_ok(""); // chown -R staged_db
  runner.push_ok(""); // verify staged copy
  runner.push_ok(""); // stop
  runner.push_ok(""); // run install
  runner.push_ok(""); // run verify
  run_restore(&runner, &cfg, &bdir, false).await?;
  assert!(
    !runner
      .recorded()
      .last()
      .is_some_and(|spec| spec.args.contains(&"up".to_owned()))
  );
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn restore_rejects_missing_files_busy_lock_and_bad_data_dir() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_cfg(dir.path())?;
  let bdir = seed_backup_dir(dir.path(), "backup", b"redb-bytes")?;
  let runner = MockRunner::default();

  assert_err_contains(
    run_restore(&runner, &cfg, &dir.path().join("missing"), false).await,
    "Missing backup database",
  );
  let held = ControlLock::try_acquire(&cfg.lock_path, LockMode::Exclusive)?;
  assert_err_contains(run_restore(&runner, &cfg, &bdir, false).await, "active");
  drop(held);

  runner.push_ok(""); // chown -h lock
  runner.push_ok(
    r#"{"services":{"botge":{"working_dir":"/app","environment":{"BOTGE_DATA_DIR":"/tmp/bad"}}}}"#,
  );
  assert_err_contains(run_restore(&runner, &cfg, &bdir, false).await, "/app/data");

  let empty_bdir = dir.path().join("empty_bdir");
  fs::create_dir_all(&empty_bdir)?;
  assert_err_contains(
    run_restore(&runner, &cfg, &empty_bdir, false).await,
    "Missing backup database",
  );
  fs::write(empty_bdir.join("SHA256SUMS"), b"00  botge.redb\n")?;
  assert_err_contains(
    run_restore(&runner, &cfg, &empty_bdir, false).await,
    "Missing backup database",
  );
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn backup_and_restore_propagate_compose_command_errors() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_cfg(dir.path())?;
  let runner = MockRunner::default();
  let bdir = seed_backup_dir(dir.path(), "backup", b"redb-data")?;
  let bdest_err = dir.path().join("backup_err");

  runner.push_ok(""); // chown -h lock
  runner.push_err_code(1, "ps err");
  assert_err_contains(run_backup(&runner, &cfg, &bdest_err).await, "ps err");

  runner.push_ok(""); // chown -h lock
  runner.push_ok("cid1\n");
  runner.push_ok("{bad-json");
  assert_err_contains(
    run_backup(&runner, &cfg, &bdest_err).await,
    "key must be a string",
  );

  runner.push_ok(""); // chown -h lock
  runner.push_ok("cid1\n");
  runner.push_ok(r#"{"WorkingDir":"/app","Env":[]}"#);
  runner.push_ok("   \n"); // empty image ID
  assert_err_contains(run_backup(&runner, &cfg, &bdest_err).await, "empty image");

  runner.push_ok(""); // chown -h lock
  runner.push_err_code(1, "cfg err");
  assert_err_contains(run_restore(&runner, &cfg, &bdir, false).await, "cfg err");

  runner.push_ok(""); // chown -h lock
  runner.push_ok("{bad");
  assert_err_contains(
    run_restore(&runner, &cfg, &bdir, false).await,
    "key must be a string",
  );

  runner.push_ok(""); // chown -h lock
  runner.push_ok(r#"{"services":{}}"#);
  assert_err_contains(run_restore(&runner, &cfg, &bdir, false).await, "botge");

  queue_compose_config_ok(&runner);
  runner.push_ok(""); // chown -R stage_dir
  runner.push_ok(""); // chown -R staged_db
  runner.push_ok(""); // verify staged copy
  runner.push_err_code(1, "stop err");
  assert_err_contains(run_restore(&runner, &cfg, &bdir, false).await, "stop err");

  queue_compose_config_ok(&runner);
  runner.push_ok(""); // chown -R stage_dir
  runner.push_ok(""); // chown -R staged_db
  runner.push_ok(""); // verify staged copy
  runner.push_ok(""); // stop
  runner.push_ok(""); // run install
  runner.push_ok(""); // run verify
  runner.push_err_code(1, "start failed");
  assert_err_contains(
    run_restore(&runner, &cfg, &bdir, true).await,
    "start failed",
  );
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn backup_covers_io_state_and_restart_spawn_errors() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_cfg(dir.path())?;
  let runner = MockRunner::default();
  let bdir = seed_backup_dir(dir.path(), "backup", b"redb-data")?;
  let bdest_err = dir.path().join("backup_err");

  let held2 = ControlLock::try_acquire(&cfg.lock_path, LockMode::Exclusive)?;
  assert_err_contains(run_backup(&runner, &cfg, &bdest_err).await, "active");
  drop(held2);

  runner.push_ok(""); // chown -h lock
  runner.push_ok("\n"); // empty container id
  assert_err_contains(
    run_backup(&runner, &cfg, &bdest_err).await,
    "must be running",
  );

  runner.push_ok(""); // chown -h lock
  runner.push_ok("cid1\n");
  runner.push_err_code(1, "inspect cfg err");
  assert_err_contains(
    run_backup(&runner, &cfg, &bdest_err).await,
    "inspect cfg err",
  );

  runner.push_ok(""); // chown -h lock
  runner.push_ok("cid1\n");
  runner.push_ok(r#"{"WorkingDir":"/app","Env":[]}"#);
  runner.push_err_code(1, "inspect img err");
  assert_err_contains(
    run_backup(&runner, &cfg, &bdest_err).await,
    "inspect img err",
  );

  runner.push_ok(""); // chown -h lock
  runner.push_ok("cid1\n");
  runner.push_ok(r#"{"WorkingDir":"/app","Env":[]}"#);
  runner.push_ok("sha256:abc\n");
  assert_err_contains(
    run_backup(&runner, &cfg, Path::new("/dev/null/sub")).await,
    "Not a directory",
  );

  // Missing botge.redb after cp triggers sha256_file error; corrupt state.json triggers load error.
  let bdest_nocp = dir.path().join("backup_nocp");
  runner.push_ok(""); // chown -h lock
  runner.push_ok("cid1\n");
  runner.push_ok(r#"{"WorkingDir":"/app","Env":[]}"#);
  runner.push_ok("sha256:abc\n");
  runner.push_ok(""); // chown -R stage_dir
  runner.push_ok(""); // stop
  runner.push_ok(""); // cp (did not create botge.redb)
  runner.push_ok(""); // verify
  runner.push_ok(""); // up -d
  assert_err_contains(
    run_backup(&runner, &cfg, &bdest_nocp).await,
    "No such file or directory",
  );

  fs::write(cfg.app_dir.join("state.json"), "{bad")?;
  runner.push_ok(""); // chown -h lock
  assert_err_contains(
    run_backup(&runner, &cfg, &dir.path().join("b_bad_state")).await,
    "Failed to parse state file",
  );
  runner.push_ok(""); // chown -h lock
  assert_err_contains(
    run_restore(&runner, &cfg, &bdir, false).await,
    "Failed to parse state file",
  );
  runner.assert_drained();

  let mut bad_lock_cfg = test_cfg(dir.path())?;
  bad_lock_cfg.lock_path = PathBuf::from("/");
  assert_err_contains(
    run_backup(&runner, &bad_lock_cfg, &dir.path().join("b_bad_lock")).await,
    "parent directory",
  );
  assert_err_contains(
    run_restore(&runner, &bad_lock_cfg, &bdir, false).await,
    "parent directory",
  );

  let dir2 = tempdir()?;
  let cfg2 = test_cfg(dir2.path())?;
  let cp_runner = BackupCpRunner {
    inner: MockRunner::default(),
  };
  cp_runner.inner.push_ok(""); // chown -h lock
  cp_runner.inner.push_ok("cid1\n");
  cp_runner.inner.push_ok(r#"{"WorkingDir":"/app","Env":[]}"#);
  cp_runner.inner.push_ok("sha256:abc\n");
  cp_runner.inner.push_ok(""); // chown -R stage_dir
  cp_runner.inner.push_ok(""); // stop
  cp_runner.inner.push_ok(""); // cp
  cp_runner.inner.push_ok(""); // verify
  cp_runner.inner.push_spawn_err("start spawn err");
  assert_err_contains(
    run_backup(&cp_runner, &cfg2, &dir.path().join("b_restart_spawn")).await,
    "start spawn err",
  );
  cp_runner.inner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn backup_and_restore_cover_chown_errors() -> Result<()> {
  let dir = tempdir()?;
  let cfg2 = test_cfg(dir.path())?;
  let runner = MockRunner::default();
  let bdir = seed_backup_dir(dir.path(), "backup", b"redb-data")?;

  runner.push_err_code(1, "chown lock err");
  assert_err_contains(
    run_backup(&runner, &cfg2, &dir.path().join("b_chown_err")).await,
    "chown lock err",
  );
  runner.push_err_code(1, "chown lock err");
  assert_err_contains(
    run_restore(&runner, &cfg2, &bdir, false).await,
    "chown lock err",
  );

  runner.push_ok(""); // chown -h lock
  runner.push_ok("cid1\n");
  runner.push_ok(r#"{"WorkingDir":"/app","Env":[]}"#);
  runner.push_ok("sha256:abc\n");
  runner.push_err_code(1, "chown stage err");
  assert_err_contains(
    run_backup(&runner, &cfg2, &dir.path().join("b_stage_err")).await,
    "chown stage err",
  );

  runner.push_ok(""); // chown -h lock
  runner.push_ok("cid1\n");
  runner.push_ok(r#"{"WorkingDir":"/app","Env":[]}"#);
  runner.push_ok("sha256:abc\n");
  runner.push_ok(""); // chown -R stage_dir
  runner.push_ok(""); // stop
  runner.push_ok(""); // cp
  runner.push_ok(""); // verify
  runner.push_err_code(1, "up failed");
  assert_err_contains(
    run_backup(&runner, &cfg2, &dir.path().join("b_restart_fail")).await,
    "up failed",
  );

  let no_sums = dir.path().join("no_sums");
  fs::create_dir_all(&no_sums)?;
  fs::write(no_sums.join("botge.redb"), b"redb-data")?;
  assert_err_contains(
    run_restore(&runner, &cfg2, &no_sums, false).await,
    "SHA256SUMS",
  );

  queue_compose_config_ok(&runner);
  runner.push_ok(""); // chown -R stage_dir
  runner.push_ok(""); // chown -R staged_db
  runner.push_ok(""); // verify staged copy
  runner.push_ok(""); // stop
  runner.push_ok(""); // run install
  runner.push_ok(""); // run verify
  run_restore(&runner, &cfg2, &bdir, false).await?;
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn backup_and_restore_cover_fs_and_metadata_errors() -> Result<()> {
  let dir = tempdir()?;
  let cfg2 = test_cfg(dir.path())?;
  let runner = MockRunner::default();
  let bdir = seed_backup_dir(dir.path(), "backup", b"redb-data")?;
  let hex = hex::encode(Sha256::digest(b"redb-data"));

  // Unreadable SHA256SUMS (0000) fails read_to_string; unreadable botge.redb (0000) fails sha256_file.
  let sums_dir_bak = dir.path().join("sums_dir_bak");
  fs::create_dir_all(&sums_dir_bak)?;
  fs::write(sums_dir_bak.join("SHA256SUMS"), b"x")?;
  fs::set_permissions(
    sums_dir_bak.join("SHA256SUMS"),
    fs::Permissions::from_mode(0o000),
  )?;
  fs::write(sums_dir_bak.join("botge.redb"), b"x")?;
  let res_sums = run_restore(&runner, &cfg2, &sums_dir_bak, false).await;
  fs::set_permissions(
    sums_dir_bak.join("SHA256SUMS"),
    fs::Permissions::from_mode(0o600),
  )?;
  assert_err_contains(res_sums, "Permission denied");

  let db_dir_bak = dir.path().join("db_dir_bak");
  fs::create_dir_all(&db_dir_bak)?;
  fs::write(db_dir_bak.join("botge.redb"), b"x")?;
  fs::set_permissions(
    db_dir_bak.join("botge.redb"),
    fs::Permissions::from_mode(0o000),
  )?;
  fs::write(
    db_dir_bak.join("SHA256SUMS"),
    format!("{hex}  botge.redb\n"),
  )?;
  let res_db = run_restore(&runner, &cfg2, &db_dir_bak, false).await;
  fs::set_permissions(
    db_dir_bak.join("botge.redb"),
    fs::Permissions::from_mode(0o600),
  )?;
  assert_err_contains(res_db, "SHA-256");

  queue_compose_config_ok(&runner);
  runner.push_ok(""); // chown -R stage_dir
  runner.push_err_code(1, "chown staged db err");
  assert_err_contains(
    run_restore(&runner, &cfg2, &bdir, false).await,
    "chown staged db err",
  );

  let mut file_home_cfg = test_cfg(dir.path())?;
  let file_home = dir.path().join("home_as_file");
  fs::write(&file_home, b"not-a-dir")?;
  file_home_cfg.home_dir = file_home;
  queue_compose_config_ok(&runner);
  assert_err_contains(
    run_restore(&runner, &file_home_cfg, &bdir, false).await,
    "File exists",
  );
  runner.assert_drained();

  let meta_dir1 = dir.path().join("meta1");
  fs::create_dir_all(meta_dir1.join("image-id"))?;
  assert_err_contains(
    super::write_backup_metadata(&meta_dir1, &bdir.join("botge.redb"), "img"),
    "directory",
  );

  let meta_dir2 = dir.path().join("meta2");
  fs::create_dir_all(&meta_dir2)?;
  assert_err_contains(
    super::write_backup_metadata(&meta_dir2, &meta_dir2.join("missing.redb"), "img"),
    "SHA-256",
  );

  let meta_dir3 = dir.path().join("meta3");
  fs::create_dir_all(meta_dir3.join("SHA256SUMS"))?;
  assert_err_contains(
    super::write_backup_metadata(&meta_dir3, &bdir.join("botge.redb"), "img"),
    "directory",
  );
  Ok(())
}

#[tokio::test]
async fn restore_verifies_the_backup_before_touching_the_live_database() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_cfg(dir.path())?;
  let bdir = seed_backup_dir(dir.path(), "backup", b"corrupt")?;
  let compose_config = r#"{"services":{"botge":{"working_dir":"/app","environment":{}}}}"#;
  let is_stop = |spec: &CommandSpec| spec.args.iter().any(|arg| arg == "stop");

  let runner = MockRunner::default();
  runner.push_ok(""); // chown -h lock
  runner.push_ok(compose_config);
  runner.push_ok(""); // chown -R stage_dir
  runner.push_ok(""); // chown -R staged_db
  runner.push_err_code(1, "schema version 2 is not supported");
  let error = run_restore(&runner, &cfg, &bdir, true)
    .await
    .err()
    .map(|error| error.to_string());
  assert_eq!(
    error.as_deref(),
    Some("The backup failed verification. Botge and its live database were not changed.")
  );
  let calls = runner.recorded();
  assert!(!calls.iter().any(is_stop));
  let staged_check = calls.last().map_or_else(Vec::new, |spec| spec.args.clone());
  assert!(staged_check.ends_with(&["--verify-database".to_owned(), "/restore.redb".to_owned()]));
  runner.assert_drained();

  let runner = MockRunner::default();
  for stdout in ["", compose_config, "", "", "", "", "", ""] {
    runner.push_ok(stdout);
  }
  run_restore(&runner, &cfg, &bdir, false).await?;
  let calls = runner.recorded();
  let stop = calls.iter().position(is_stop);
  let install = calls.iter().position(|spec| {
    spec
      .args
      .iter()
      .any(|arg| arg.contains("botge.redb.pre-restore"))
  });
  assert_eq!(stop.map(|at| at + 1), install);
  assert!(stop > Some(0));
  runner.assert_drained();

  let runner = MockRunner::default();
  for stdout in ["", compose_config, "", "", "", "", ""] {
    runner.push_ok(stdout);
  }
  runner.push_err_code(1, "bad");
  runner.push_ok(""); // put back
  let error = run_restore(&runner, &cfg, &bdir, false)
    .await
    .err()
    .map(|error| error.to_string());
  assert_eq!(
    error.as_deref(),
    Some("The previous database was put back. Botge is stopped.")
  );
  let put_back = runner
    .recorded()
    .last()
    .map_or_else(Vec::new, |spec| spec.args.clone());
  assert!(put_back.iter().any(|arg| arg == PUT_BACK_SCRIPT));
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn a_failed_install_reports_what_was_put_back_and_started() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_cfg(dir.path())?;
  let bdir = seed_backup_dir(dir.path(), "backup", b"good")?;
  let compose_config = r#"{"services":{"botge":{"working_dir":"/app","environment":{}}}}"#;

  let runner = MockRunner::default();
  for stdout in ["", compose_config, "", "", "", ""] {
    runner.push_ok(stdout);
  }
  runner.push_err_code(1, "install failed");
  runner.push_ok(""); // put back
  runner.push_ok(""); // up -d
  let error = run_restore(&runner, &cfg, &bdir, true)
    .await
    .err()
    .map_or_else(String::new, |error| format!("{error:#}"));
  assert!(error.starts_with(
    "The previous database was put back and Botge was started again.: Installing the backup \
     failed.: "
  ));
  assert!(error.ends_with("install failed"));
  runner.assert_drained();

  let runner = MockRunner::default();
  for stdout in ["", compose_config, "", "", "", ""] {
    runner.push_ok(stdout);
  }
  runner.push_err_code(1, "install failed");
  runner.push_ok(""); // put back
  runner.push_err_code(1, "unhealthy");
  let error = run_restore(&runner, &cfg, &bdir, true)
    .await
    .err()
    .map(|error| error.to_string());
  assert!(error.is_some_and(|text| text.contains("put back, but Botge did not start")));
  runner.assert_drained();

  let runner = MockRunner::default();
  for stdout in ["", compose_config, "", "", "", ""] {
    runner.push_ok(stdout);
  }
  runner.push_err_code(1, "install failed");
  runner.push_err_code(1, "docker gone");
  let error = run_restore(&runner, &cfg, &bdir, true)
    .await
    .err()
    .map(|error| error.to_string());
  assert!(error.is_some_and(|text| text.contains("/app/data/botge.redb.pre-restore")));
  runner.assert_drained();
  Ok(())
}

/// Runs `script` with `sh -e` against `data` in place of `/app/data`, and `restore` as the
/// mounted backup. The install owner flags need root, so they are left out.
fn run_script(script: &str, data: &Path, restore: &Path) -> Result<bool> {
  let script = script
    .replace("-o 1000 -g 1000 ", "")
    .replace("/restore.redb", &restore.display().to_string())
    .replace("/app/data", &data.display().to_string());
  Ok(
    std::process::Command::new("sh")
      .args(["-ec", &script])
      .status()?
      .success(),
  )
}

fn read(path: &Path) -> Option<String> {
  fs::read_to_string(path).ok()
}

#[test]
fn a_failed_restore_puts_the_previous_database_back_and_can_be_retried() -> Result<()> {
  let dir = tempdir()?;
  let data = dir.path().join("data");
  fs::create_dir_all(&data)?;
  let live = data.join("botge.redb");
  let pre = data.join("botge.redb.pre-restore");
  let bad = dir.path().join("bad.redb");
  let good = dir.path().join("good.redb");
  fs::write(&bad, "bad")?;
  fs::write(&good, "good")?;
  fs::write(&live, "original")?;
  fs::write(&pre, "older")?;

  // A rejected install is undone, and undoing twice changes nothing more.
  assert!(run_script(INSTALL_SCRIPT, &data, &bad)?);
  assert_eq!(read(&live).as_deref(), Some("bad"));
  assert!(run_script(PUT_BACK_SCRIPT, &data, &bad)?);
  assert!(run_script(PUT_BACK_SCRIPT, &data, &bad)?);
  assert_eq!(read(&live).as_deref(), Some("original"));

  // The retry keeps the original, not the rejected copy, as the previous database.
  assert!(run_script(INSTALL_SCRIPT, &data, &good)?);
  assert_eq!(read(&live).as_deref(), Some("good"));
  assert_eq!(read(&pre).as_deref(), Some("original"));
  // A failed check keeps the install marker for the put-back; a passing one removes it.
  let marker = data.join(".botge.redb.restore-moved");
  let check = |result: &str| VERIFY_SCRIPT.replace("/app/botge --verify-database", result);
  assert!(!run_script(&check("false"), &data, &good)?);
  assert!(marker.exists());
  assert!(run_script(&check("true"), &data, &good)?);
  assert!(!marker.exists());

  // Without a database before the restore, undoing removes the rejected copy.
  fs::remove_file(&live)?;
  fs::remove_file(&pre)?;
  assert!(run_script(INSTALL_SCRIPT, &data, &bad)?);
  assert!(run_script(PUT_BACK_SCRIPT, &data, &bad)?);
  assert_eq!(read(&live), None);

  // An install that fails before moving anything leaves the live database alone.
  fs::write(&live, "original")?;
  fs::write(&pre, "older")?;
  assert!(!run_script(
    INSTALL_SCRIPT,
    &data,
    &dir.path().join("missing.redb")
  )?);
  assert!(run_script(PUT_BACK_SCRIPT, &data, &bad)?);
  assert_eq!(read(&live).as_deref(), Some("original"));
  assert_eq!(read(&pre).as_deref(), Some("older"));
  Ok(())
}
