//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use std::fs;

use anyhow::Result;
use tempfile::tempdir;

use super::run_import_data;
use crate::{
  InstanceName,
  compose::tests::{MockEnv, MockRunner, assert_err_contains},
  config::InstanceConfig,
  runner::{OsRelease, SysEnv},
};

/// Mock root environment.
#[derive(Debug, Clone, Copy)]
struct RootEnv;

impl SysEnv for RootEnv {
  fn effective_uid(&self) -> impl Future<Output = Result<u32>> + Send {
    std::future::ready(Ok(0))
  }

  fn os_release(&self) -> impl Future<Output = Result<OsRelease>> + Send {
    std::future::ready(Ok(OsRelease {
      id: "debian".to_owned(),
      version_id: "13".to_owned(),
      version_codename: "trixie".to_owned(),
    }))
  }

  fn now_unix(&self) -> u64 {
    0
  }
}

#[tokio::test]
async fn import_data_validates_preconditions_and_runs_import() -> Result<()> {
  let dir = tempdir()?;
  let src = dir.path().join("legacy_data");
  fs::create_dir_all(&src)?;

  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.app_dir = dir.path().to_path_buf();
  cfg.home_dir = dir.path().to_path_buf();
  cfg.lock_path = dir.path().join("botge.lock");

  let runner = MockRunner::default();
  assert_err_contains(
    run_import_data(&runner, &MockEnv { now: 0 }, &cfg, &src).await,
    "root",
  );
  assert_err_contains(
    run_import_data(&runner, &RootEnv, &cfg, &dir.path().join("missing")).await,
    "directory",
  );

  // UID mismatch rejected.
  runner.push_ok("9999\n");
  assert_err_contains(run_import_data(&runner, &RootEnv, &cfg, &src).await, "UID");

  // Unsupported BOTGE_DATA_DIR rejected.
  runner.push_ok("2000\n");
  runner.push_ok(""); // chown -h lock
  runner.push_ok(
    r#"{"services":{"botge":{"working_dir":"/app","environment":{"BOTGE_DATA_DIR":"/tmp/x"}}}}"#,
  );
  assert_err_contains(
    run_import_data(&runner, &RootEnv, &cfg, &src).await,
    "/app/data",
  );

  // Happy path.
  runner.push_ok("2000\n");
  runner.push_ok(""); // chown -h lock
  runner.push_ok(r#"{"services":{"botge":{"working_dir":"/app","environment":{}}}}"#);
  runner.push_ok(""); // chown -R stage_dir
  runner.push_ok(""); // chown -R staged files
  runner.push_ok(""); // stop
  runner.push_ok(""); // run
  run_import_data(&runner, &RootEnv, &cfg, &src).await?;

  // Busy lock rejected.
  let held =
    crate::lock::ControlLock::try_acquire(&cfg.lock_path, crate::lock::LockMode::Exclusive)?;
  runner.push_ok("2000\n");
  assert_err_contains(
    run_import_data(&runner, &RootEnv, &cfg, &src).await,
    "Another control operation",
  );
  drop(held);

  // Missing control user rejected.
  runner.push_err_code(1, "no such user");
  assert_err_contains(
    run_import_data(&runner, &RootEnv, &cfg, &src).await,
    "does not exist",
  );
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn import_data_propagates_command_and_symlink_errors() -> Result<()> {
  let dir = tempdir()?;
  let src = dir.path().join("legacy_data");
  fs::create_dir_all(&src)?;

  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.app_dir = dir.path().to_path_buf();
  cfg.home_dir = dir.path().to_path_buf();
  cfg.lock_path = dir.path().join("botge.lock");
  let runner = MockRunner::default();

  // Container import failure surfaces error.
  runner.push_ok("2000\n");
  runner.push_ok(""); // chown -h lock
  runner.push_ok(r#"{"services":{"botge":{"working_dir":"/app","environment":{}}}}"#);
  runner.push_ok(""); // chown -R stage_dir
  runner.push_ok(""); // chown -R staged files
  runner.push_ok(""); // stop
  runner.push_err_code(1, "not empty");
  assert_err_contains(
    run_import_data(&runner, &RootEnv, &cfg, &src).await,
    "not empty",
  );

  // Non-numeric UID, compose config error, bad JSON, missing botge service, and stop failure.
  runner.push_ok("not-a-uid\n");
  assert_err_contains(
    run_import_data(&runner, &RootEnv, &cfg, &src).await,
    "digit",
  );

  runner.push_ok("2000\n");
  runner.push_ok(""); // chown -h lock
  runner.push_err_code(1, "cfg err");
  assert_err_contains(
    run_import_data(&runner, &RootEnv, &cfg, &src).await,
    "cfg err",
  );

  runner.push_ok("2000\n");
  runner.push_ok(""); // chown -h lock
  runner.push_ok("{bad");
  assert_err_contains(
    run_import_data(&runner, &RootEnv, &cfg, &src).await,
    "key must be a string",
  );

  runner.push_ok("2000\n");
  runner.push_ok(""); // chown -h lock
  runner.push_ok(r#"{"services":{}}"#);
  assert_err_contains(
    run_import_data(&runner, &RootEnv, &cfg, &src).await,
    "botge",
  );

  runner.push_ok("2000\n");
  runner.push_ok(""); // chown -h lock
  runner.push_ok(r#"{"services":{"botge":{"working_dir":"/app","environment":{}}}}"#);
  runner.push_ok(""); // chown -R stage_dir
  runner.push_ok(""); // chown -R staged files
  runner.push_err_code(1, "stop err");
  assert_err_contains(
    run_import_data(&runner, &RootEnv, &cfg, &src).await,
    "stop err",
  );

  // chown -h lock failure and symlink inside source_dir are rejected.
  runner.push_ok("2000\n");
  runner.push_err_code(1, "chown lock err");
  assert_err_contains(
    run_import_data(&runner, &RootEnv, &cfg, &src).await,
    "chown lock err",
  );

  let sym_src = dir.path().join("sym_src");
  fs::create_dir_all(&sym_src)?;
  fs::write(sym_src.join("real"), b"x")?;
  std::os::unix::fs::symlink(sym_src.join("real"), sym_src.join("link"))?;
  runner.push_ok("2000\n");
  runner.push_ok(""); // chown -h lock
  runner.push_ok(r#"{"services":{"botge":{"working_dir":"/app","environment":{}}}}"#);
  runner.push_ok(""); // chown -R stage_dir
  assert_err_contains(
    run_import_data(&runner, &RootEnv, &cfg, &sym_src).await,
    "Symlinks are not allowed",
  );
  runner.assert_drained();
  Ok(())
}
