//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use anyhow::Result;

use super::{grant_access, list_access, revoke_access, validate_username};
use crate::{
  InstanceName,
  compose::tests::{MockRunner, assert_err_contains},
  config::InstanceConfig,
};

#[tokio::test]
async fn access_commands_validate_and_invoke_group_tools() -> Result<()> {
  validate_username("alice_1-ci")?;
  validate_username("_svc")?;
  for bad in ["", "1alice", "Alice", &"a".repeat(33), "a.b"] {
    assert_err_contains(validate_username(bad), "Username");
  }

  let cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  let runner = MockRunner::default();

  runner.push_ok("");
  grant_access(&runner, &cfg, "alice").await?;
  runner.push_err_code(1, "unknown user");
  assert_err_contains(grant_access(&runner, &cfg, "alice").await, "unknown user");

  runner.push_ok("");
  revoke_access(&runner, &cfg, "alice").await?;
  runner.push_err_code(1, "not a member");
  assert_err_contains(revoke_access(&runner, &cfg, "alice").await, "not a member");

  runner.push_ok("botge_trigger:x:2001:alice,bob\n");
  let members = list_access(&runner, &cfg).await?;
  assert_eq!(members, vec!["alice", "bob"]);

  runner.push_err_code(2, "no such group");
  assert_err_contains(list_access(&runner, &cfg).await, "no such group");

  assert_err_contains(grant_access(&runner, &cfg, "Bad").await, "Username");
  assert_err_contains(revoke_access(&runner, &cfg, "Bad").await, "Username");
  runner.push_spawn_err("no gpasswd");
  assert_err_contains(grant_access(&runner, &cfg, "alice").await, "no gpasswd");
  runner.push_spawn_err("no gpasswd");
  assert_err_contains(revoke_access(&runner, &cfg, "alice").await, "no gpasswd");
  runner.push_spawn_err("no getent");
  assert_err_contains(list_access(&runner, &cfg).await, "no getent");
  runner.assert_drained();
  Ok(())
}
