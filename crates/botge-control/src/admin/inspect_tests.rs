//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use std::fs;

use anyhow::Result;
use tempfile::tempdir;

use super::run_inspect;
use crate::{InstanceName, compose::tests::MockRunner, config::InstanceConfig};

#[tokio::test]
async fn inspect_runs_all_checks_even_when_some_fail() -> Result<()> {
  let dir = tempdir()?;
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.app_dir = dir.path().to_path_buf();

  let runner = MockRunner::default();
  runner.push_ok("active\n");
  runner.push_ok("journal\n");
  runner.push_ok("docker active\n");
  runner.push_ok("botge running\n");
  runner.push_ok("botge logs\n");

  let all_ok = run_inspect(&runner, &cfg).await;
  assert_eq!(all_ok.len(), 6);
  assert!(all_ok.iter().all(|check| check.ok));

  // Second run with partial failures and corrupt state.json.
  fs::write(dir.path().join("state.json"), "{bad")?;
  runner.push_err_code(3, "inactive");
  runner.push_spawn_err("journalctl missing");
  runner.push_ok("docker active\n");
  runner.push_ok("ps\n");
  runner.push_ok("logs\n");

  let mixed = run_inspect(&runner, &cfg).await;
  assert_eq!(mixed.len(), 6);
  assert!(!mixed.iter().all(|check| check.ok));
  Ok(())
}

#[tokio::test]
async fn inspect_verifies_pqc_audit_chain_when_present() -> Result<()> {
  let dir = tempdir()?;
  let cfg_dir = dir.path().join("etc");
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.home_dir = dir.path().join("home");
  cfg.app_dir = cfg.home_dir.join("botge");
  fs::create_dir_all(&cfg.app_dir)?;
  fs::write(
    cfg.app_dir.join("state.json"),
    r#"{"version":1,"services":{}}"#,
  )?;

  let runner = MockRunner::default();
  runner.push_ok(""); // chown -R app/.pqc
  drop(crate::admin::pqc::run_keygen(&runner, &cfg_dir, &cfg).await?);
  runner.push_ok(""); // chown -R state.chain.json
  let _ = crate::admin::pqc::run_audit_init(&runner, &cfg, 100).await?;

  for _ in 0..5 {
    runner.push_ok("ok\n");
  }
  let ok_checks = super::run_inspect_with_pqc(&runner, &cfg, Some(&cfg_dir)).await;
  assert_eq!(ok_checks.len(), 7);
  assert!(ok_checks.iter().all(|check| check.ok));

  // Tamper state.json so the audit chain check fails.
  fs::write(
    cfg.app_dir.join("state.json"),
    r#"{"version":1,"services":{"botge":{}}}"#,
  )?;
  for _ in 0..5 {
    runner.push_ok("ok\n");
  }
  let bad_checks = super::run_inspect_with_pqc(&runner, &cfg, Some(&cfg_dir)).await;
  assert_eq!(bad_checks.len(), 7);
  assert_eq!(bad_checks.last().map(|check| check.ok), Some(false));
  Ok(())
}
