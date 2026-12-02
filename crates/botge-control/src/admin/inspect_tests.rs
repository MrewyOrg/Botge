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
