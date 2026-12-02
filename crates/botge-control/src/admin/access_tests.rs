//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use std::assert_matches;

use anyhow::Result;

use super::{grant_access, list_access, revoke_access, validate_username};
use crate::{InstanceName, compose::tests::MockRunner, config::InstanceConfig};

#[tokio::test]
async fn access_commands_validate_and_invoke_group_tools() -> Result<()> {
  validate_username("alice_1-ci")?;
  validate_username("_svc")?;
  for bad in ["", "1alice", "Alice", &"a".repeat(33), "a.b"] {
    assert_matches!(validate_username(bad), Err(_));
  }

  let cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  let runner = MockRunner::default();

  runner.push_ok("");
  grant_access(&runner, &cfg, "alice").await?;
  runner.push_err_code(1, "unknown user");
  assert_matches!(grant_access(&runner, &cfg, "alice").await, Err(_));

  runner.push_ok("");
  revoke_access(&runner, &cfg, "alice").await?;
  runner.push_err_code(1, "not a member");
  assert_matches!(revoke_access(&runner, &cfg, "alice").await, Err(_));

  runner.push_ok("botge_trigger:x:2001:alice,bob\n");
  let members = list_access(&runner, &cfg).await?;
  assert_eq!(members, vec!["alice", "bob"]);

  runner.push_err_code(2, "no such group");
  assert_matches!(list_access(&runner, &cfg).await, Err(_));

  assert_matches!(grant_access(&runner, &cfg, "Bad").await, Err(_));
  assert_matches!(revoke_access(&runner, &cfg, "Bad").await, Err(_));
  runner.push_spawn_err("no gpasswd");
  assert_matches!(grant_access(&runner, &cfg, "alice").await, Err(_));
  runner.push_spawn_err("no gpasswd");
  assert_matches!(revoke_access(&runner, &cfg, "alice").await, Err(_));
  runner.push_spawn_err("no getent");
  assert_matches!(list_access(&runner, &cfg).await, Err(_));
  Ok(())
}
