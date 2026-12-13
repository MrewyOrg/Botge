//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use std::fs;

use anyhow::Result;
use tempfile::tempdir;

use super::run_teardown;
use crate::{
  InstanceName,
  admin::{HostPaths, config_path_for},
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
async fn teardown_requires_root_and_delete_confirmation() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("botge-control"),
    home_base: dir.path().join("var"),
  };
  fs::create_dir_all(&paths.config_dir)?;
  fs::create_dir_all(&paths.systemd_dir)?;
  let cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.save_atomic(&config_path_for(&paths.config_dir, &cfg.name))?;
  fs::write(paths.systemd_dir.join("botge-control-botge.socket"), "")?;
  fs::write(paths.systemd_dir.join("botge-control-botge@.service"), "")?;

  let runner = MockRunner::default();
  assert_err_contains(
    run_teardown(&runner, &MockEnv { now: 0 }, &paths, &cfg, "DELETE").await,
    "root",
  );
  assert_err_contains(
    run_teardown(&runner, &RootEnv, &paths, &cfg, "no").await,
    "DELETE",
  );

  runner.push_ok(""); // systemctl disable socket
  runner.push_ok("botge-control-botge@1.service active\n"); // list-units
  runner.push_ok(""); // stop unit
  runner.push_ok("2000\n"); // id -u
  runner.push_ok(""); // disable docker
  runner.push_ok(""); // disable-linger
  runner.push_ok(""); // terminate-user
  runner.push_ok(""); // stop user@2000.service
  runner.push_ok(""); // userdel -r
  runner.push_ok(""); // getent group trigger
  runner.push_ok(""); // groupdel trigger
  runner.push_ok(""); // getent group user
  runner.push_ok(""); // groupdel user
  runner.push_ok(""); // daemon-reload
  runner.push_ok(""); // reset-failed

  run_teardown(&runner, &RootEnv, &paths, &cfg, "DELETE").await?;
  assert!(!config_path_for(&paths.config_dir, &cfg.name).exists());
  assert!(
    !paths
      .systemd_dir
      .join("botge-control-botge.socket")
      .exists()
  );

  // Idempotent teardown when user, groups, and unit files are already absent.
  runner.push_ok(""); // list-units (empty)
  runner.push_err_code(1, "no such user"); // id -u
  runner.push_err_code(2, "no group"); // getent group trigger
  runner.push_err_code(2, "no group"); // getent group user
  runner.push_ok(""); // daemon-reload
  runner.push_ok(""); // reset-failed
  run_teardown(&runner, &RootEnv, &paths, &cfg, "DELETE").await?;
  Ok(())
}

#[tokio::test]
async fn teardown_propagates_command_and_filesystem_errors() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("bin").join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  let runner = MockRunner::default();

  // userdel failure surfaces error.
  runner.push_ok("\n"); // list-units with blank line
  runner.push_ok("2000\n"); // id -u
  runner.push_ok(""); // disable docker
  runner.push_ok(""); // disable-linger
  runner.push_ok(""); // terminate-user
  runner.push_ok(""); // stop user@2000.service
  runner.push_err_code(1, "userdel busy"); // userdel -r
  assert_err_contains(
    run_teardown(&runner, &RootEnv, &paths, &cfg, "DELETE").await,
    "userdel busy",
  );

  // Spawn error on systemctl list-units propagates.
  runner.push_spawn_err("systemctl missing");
  assert_err_contains(
    run_teardown(&runner, &RootEnv, &paths, &cfg, "DELETE").await,
    "systemctl missing",
  );

  // Spawn error on id -u and getent group propagate.
  runner.push_ok(""); // list-units
  runner.push_spawn_err("id missing");
  assert_err_contains(
    run_teardown(&runner, &RootEnv, &paths, &cfg, "DELETE").await,
    "id missing",
  );

  runner.push_ok(""); // list-units
  runner.push_err_code(1, "no user"); // id -u
  runner.push_spawn_err("getent missing");
  assert_err_contains(
    run_teardown(&runner, &RootEnv, &paths, &cfg, "DELETE").await,
    "getent missing",
  );

  // remove_file fails when socket_file is a directory.
  let sock_dir = paths.systemd_dir.join("botge-control-botge.socket");
  fs::create_dir_all(&sock_dir)?;
  runner.push_ok(""); // disable socket
  runner.push_ok(""); // list-units
  runner.push_err_code(1, "no user"); // id -u
  runner.push_err_code(2, "no group"); // getent group trigger
  runner.push_err_code(2, "no group"); // getent group user
  let rm_expected = if cfg!(target_os = "macos") {
    "Operation not permitted"
  } else {
    "Is a directory"
  };
  assert_err_contains(
    run_teardown(&runner, &RootEnv, &paths, &cfg, "DELETE").await,
    rm_expected,
  );
  fs::remove_dir(&sock_dir)?;

  // Spawn errors on systemctl disable (when socket file exists) and daemon-reload.
  fs::write(paths.systemd_dir.join("botge-control-botge.socket"), "")?;
  runner.push_spawn_err("disable err");
  assert_err_contains(
    run_teardown(&runner, &RootEnv, &paths, &cfg, "DELETE").await,
    "disable err",
  );
  fs::remove_file(paths.systemd_dir.join("botge-control-botge.socket"))?;

  runner.push_ok(""); // list-units
  runner.push_err_code(1, "no user"); // id -u
  runner.push_err_code(2, "no group"); // getent trigger
  runner.push_err_code(2, "no group"); // getent user
  runner.push_spawn_err("daemon-reload err");
  assert_err_contains(
    run_teardown(&runner, &RootEnv, &paths, &cfg, "DELETE").await,
    "daemon-reload err",
  );

  // Empty `id -u` stdout skips `systemctl stop user@.service` cleanly.
  runner.push_ok(""); // list-units
  runner.push_ok("  \n"); // id -u (empty stdout)
  runner.push_ok(""); // disable docker
  runner.push_ok(""); // disable-linger
  runner.push_ok(""); // terminate-user
  runner.push_ok(""); // userdel -r
  runner.push_err_code(2, "no group"); // getent trigger
  runner.push_err_code(2, "no group"); // getent user
  runner.push_ok(""); // daemon-reload
  runner.push_ok(""); // reset-failed
  run_teardown(&runner, &RootEnv, &paths, &cfg, "DELETE").await?;
  runner.assert_drained();
  Ok(())
}
