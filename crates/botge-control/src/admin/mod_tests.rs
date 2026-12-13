//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use std::{fs, path::PathBuf};

use anyhow::Result;
use serde_json::json;
use tempfile::tempdir;

use super::{
  HostPaths, config_path_for, data_dir_resolves_to_app_data, ensure_root, rootless_env,
  sha256_file, verify_sha256sums,
};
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
async fn ensure_root_and_host_paths_work() -> Result<()> {
  ensure_root(&RootEnv).await?;
  assert_err_contains(ensure_root(&MockEnv { now: 0 }).await, "root");
  let paths = HostPaths::system();
  assert_eq!(paths, HostPaths::system());
  assert_ne!(format!("{paths:?}"), "");
  assert_eq!(paths.config_dir, PathBuf::from("/etc/botge-control"));
  let name = InstanceName::parse("botge")?;
  assert_eq!(
    config_path_for(&paths.config_dir, &name),
    PathBuf::from("/etc/botge-control/botge.toml")
  );
  let cfg = InstanceConfig::for_new(name, 2000, vec![]);
  let env = rootless_env(&cfg);
  assert_eq!(
    env.get("DOCKER_HOST").map(String::as_str),
    Some("unix:///run/user/2000/docker.sock")
  );
  Ok(())
}

#[test]
fn sha256_and_verify_sha256sums_validate_digests() -> Result<()> {
  let dir = tempdir()?;
  let file = dir.path().join("bin");
  fs::write(&file, b"hello")?;
  let digest = sha256_file(&file)?;
  assert_eq!(
    digest,
    "2cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7425e73043362938b9824"
  );

  let sums = format!("\n{digest}  *botge-control-linux-amd64\n");
  verify_sha256sums(&sums, "botge-control-linux-amd64", &digest)?;
  assert_err_contains(
    verify_sha256sums(&sums, "botge-control-linux-amd64", &"0".repeat(64)),
    "mismatch",
  );
  assert_err_contains(
    verify_sha256sums(&sums, "other-file", &digest),
    "other-file",
  );
  assert_err_contains(sha256_file(&dir.path().join("missing")), "SHA-256");

  // copy_dir_all copies nested directories and regular files, and rejects symlinks.
  let src = dir.path().join("src");
  let nested = src.join("sub");
  fs::create_dir_all(&nested)?;
  fs::write(src.join("a.txt"), b"alpha")?;
  fs::write(nested.join("b.txt"), b"beta")?;
  let dst = dir.path().join("dst");
  super::copy_dir_all(&src, &dst)?;
  assert_eq!(fs::read_to_string(dst.join("a.txt"))?, "alpha");
  assert_eq!(fs::read_to_string(dst.join("sub/b.txt"))?, "beta");

  std::os::unix::fs::symlink(src.join("a.txt"), src.join("link.txt"))?;
  assert_err_contains(
    super::copy_dir_all(&src, &dir.path().join("dst2")),
    "Symlinks are not allowed",
  );
  assert_err_contains(
    super::copy_dir_all(&dir.path().join("missing_src"), &dir.path().join("dst3")),
    "No such file",
  );
  let dst_file = dir.path().join("dst_file");
  fs::write(&dst_file, b"x")?;
  assert_err_contains(super::copy_dir_all(&src, &dst_file), "File exists");
  assert_err_contains(sha256_file(&dir.path().join("missing_file")), "SHA-256");
  assert_err_contains(sha256_file(dir.path()), "directory");
  Ok(())
}

#[tokio::test]
async fn stage_dir_and_lock_ownership_propagate_errors() -> Result<()> {
  struct FailingUidEnv;
  impl SysEnv for FailingUidEnv {
    fn effective_uid(&self) -> impl Future<Output = Result<u32>> + Send {
      std::future::ready(Err(anyhow::anyhow!("uid err")))
    }
    fn os_release(&self) -> impl Future<Output = Result<OsRelease>> + Send {
      std::future::ready(Err(anyhow::anyhow!("os err")))
    }
    fn now_unix(&self) -> u64 {
      0
    }
  }

  let dir = tempdir()?;
  let runner = MockRunner::default();
  assert_err_contains(ensure_root(&FailingUidEnv).await, "uid err");
  let mut bad_home_cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  let file_home = dir.path().join("file_home");
  fs::write(&file_home, b"not-a-dir")?;
  bad_home_cfg.home_dir = file_home;
  assert_err_contains(
    super::create_user_stage_dir(&runner, &bad_home_cfg, "tmp-").await,
    "File exists",
  );
  runner.push_err_code(1, "chown lock fail");
  assert_err_contains(
    super::ensure_lock_owned(&runner, &bad_home_cfg).await,
    "chown lock fail",
  );
  runner.assert_drained();
  Ok(())
}

#[test]
fn data_dir_resolves_to_app_data_checks_docker_and_compose_shapes() {
  assert!(!data_dir_resolves_to_app_data(&json!("not-an-object")));
  assert!(data_dir_resolves_to_app_data(&json!({
    "WorkingDir": "/app",
    "Env": [123, "OTHER=1", "BOTGE_DATA_DIR=./data"]
  })));
  assert!(data_dir_resolves_to_app_data(&json!({
    "WorkingDir": "/custom",
    "Env": ["BOTGE_DATA_DIR=/app/data/"]
  })));
  assert!(!data_dir_resolves_to_app_data(&json!({
    "WorkingDir": "/custom",
    "Env": ["BOTGE_DATA_DIR=data"]
  })));
  assert!(data_dir_resolves_to_app_data(&json!({
    "environment": { "BOTGE_DATA_DIR": "/app/data" }
  })));
  assert!(!data_dir_resolves_to_app_data(&json!({
    "environment": { "BOTGE_DATA_DIR": "/tmp/other" }
  })));
}
