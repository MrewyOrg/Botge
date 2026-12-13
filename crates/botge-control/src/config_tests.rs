//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use std::path::PathBuf;

use anyhow::Result;
use tempfile::tempdir;

use super::InstanceConfig;
use crate::{InstanceName, Stack, compose::tests::assert_err_contains};

#[test]
fn new_config_derives_expected_paths_and_roundtrips() -> Result<()> {
  let name = InstanceName::parse("botge_prod")?;
  let config = InstanceConfig::for_new(name, 2001, vec![Stack::Activity, Stack::Quantum]);
  assert_eq!(config.user, "botge_prod");
  assert_eq!(config.group, "botge_prod_trigger");
  assert_eq!(
    config.home_dir,
    PathBuf::from("/var/lib/botge-control/botge_prod")
  );
  assert_eq!(
    config.app_dir,
    PathBuf::from("/var/lib/botge-control/botge_prod/botge")
  );
  assert_eq!(config.runtime_dir, PathBuf::from("/run/user/2001"));
  assert_eq!(
    config.socket_path,
    PathBuf::from("/run/botge-control/botge_prod.sock")
  );
  assert_eq!(
    config.lock_path,
    PathBuf::from("/run/user/2001/botge_prod.lock")
  );

  let dir = tempdir()?;
  let path = dir.path().join("nested").join("botge_prod.toml");
  config.save_atomic(&path)?;
  let loaded = InstanceConfig::load(&path)?;
  assert_eq!(loaded, config);

  assert_err_contains(
    InstanceConfig::load(&dir.path().join("missing.toml")),
    "Failed to read instance config",
  );
  assert_err_contains(config.save_atomic(PathBuf::from("").as_path()), "parent");
  assert_err_contains(config.save_atomic(dir.path()), "Failed to persist");
  assert_err_contains(
    config.save_atomic(&path.join("under-file.toml")),
    "Failed to create parent directory",
  );
  Ok(())
}

#[test]
fn defaults_apply_when_optional_toml_fields_are_omitted() -> Result<()> {
  let raw = r#"
name = "botge"
uid = 2000
user = "botge"
group = "botge_trigger"
home_dir = "/var/lib/botge-control/botge"
app_dir = "/var/lib/botge-control/botge/botge"
runtime_dir = "/run/user/2000"
socket_path = "/run/botge-control/botge.sock"
lock_path = "/run/user/2000/botge.lock"
"#;
  let parsed = InstanceConfig::parse_toml(raw)?;
  assert_eq!(parsed.stacks, vec![]);
  assert_eq!(parsed.rollback_retention, 5);
  assert_eq!(parsed.wait_timeout_secs, 120);
  assert_err_contains(InstanceConfig::parse_toml("not = [toml"), "TOML");
  Ok(())
}

#[test]
fn validation_rejects_invalid_fields() -> Result<()> {
  let base = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);

  let mut bad_uid = base.clone();
  bad_uid.uid = 0;
  assert_err_contains(bad_uid.validate(), "UID");

  let mut bad_user = base.clone();
  bad_user.user = "other".to_owned();
  assert_err_contains(bad_user.validate(), "user");

  let mut bad_group = base.clone();
  bad_group.group = "  ".to_owned();
  assert_err_contains(bad_group.validate(), "group");

  let mut rel_path = base.clone();
  rel_path.app_dir = PathBuf::from("relative/botge");
  assert_err_contains(rel_path.validate(), "absolute");

  let mut parent_path = base.clone();
  parent_path.socket_path = PathBuf::from("/run/../etc/passwd");
  assert_err_contains(parent_path.validate(), "..");

  let mut bad_retention = base.clone();
  bad_retention.rollback_retention = 0;
  assert_err_contains(bad_retention.validate(), "rollback_retention");

  let mut bad_timeout = base.clone();
  bad_timeout.wait_timeout_secs = 5;
  assert_err_contains(bad_timeout.validate(), "wait_timeout_secs");

  let mut dup_stacks = base;
  dup_stacks.stacks = vec![Stack::Quantum, Stack::Quantum];
  assert_err_contains(dup_stacks.validate(), "Duplicate");
  assert_err_contains(dup_stacks.to_toml(), "Duplicate");
  Ok(())
}
