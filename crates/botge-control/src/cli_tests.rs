//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use anyhow::Result;
use clap::Parser as _;

use super::{
  AccessCommand, Cli, CliDeployService, CliLogService, CliStack, Command, StackCommand,
  parse_instance, parse_optional_digest,
};
use crate::{DeployService, LogService, Stack, compose::tests::assert_err_contains};

#[test]
fn cli_parses_all_socket_and_admin_subcommands() -> Result<()> {
  let hex = "a".repeat(64);
  let digest = format!("sha256:{hex}");
  assert_eq!(parse_instance("botge")?.as_str(), "botge");
  assert!(parse_optional_digest(Some(&digest))?.is_some());
  assert!(parse_optional_digest(None)?.is_none());
  assert_err_contains(parse_optional_digest(Some("bad")), "sha256");

  let deploy = Cli::try_parse_from([
    "botge-control",
    "--instance",
    "prod",
    "--json",
    "deploy",
    "botge",
    &digest,
  ])?;
  assert_eq!(deploy.instance, "prod");
  assert!(deploy.json);
  assert_ne!(format!("{deploy:?}"), "");
  assert!(matches!(deploy.command, Command::Deploy(_)));

  let setup = Cli::try_parse_from([
    "botge-control",
    "setup",
    "prod",
    "--uid",
    "4242",
    "--stacks",
    "activity,quantum",
  ])?;
  assert!(matches!(setup.command, Command::Setup(_)));

  let stack_enable = Cli::try_parse_from(["botge-control", "stack", "enable", "chemistry"])?;
  assert!(matches!(
    stack_enable.command,
    Command::Stack {
      action: StackCommand::Enable { .. }
    }
  ));

  let access_grant = Cli::try_parse_from(["botge-control", "access", "grant", "alice"])?;
  assert!(matches!(
    access_grant.command,
    Command::Access {
      action: AccessCommand::Grant { .. }
    }
  ));

  let restore = Cli::try_parse_from(["botge-control", "restore", "/tmp/b1", "--start"])?;
  assert!(matches!(restore.command, Command::Restore(_)));

  for argv in [
    vec!["botge-control", "up"],
    vec!["botge-control", "stop"],
    vec!["botge-control", "rollback", "botge"],
    vec!["botge-control", "status"],
    vec!["botge-control", "logs", "nginx", "--lines", "50"],
    vec!["botge-control", "prune"],
    vec!["botge-control", "serve", "--instance", "botge"],
    vec!["botge-control", "teardown", "botge", "--yes", "DELETE"],
    vec!["botge-control", "inspect"],
    vec!["botge-control", "backup", "/tmp/out"],
    vec!["botge-control", "import-data", "/tmp/in"],
    vec!["botge-control", "self-update", "--version", "v1.0.0"],
  ] {
    let parsed = Cli::try_parse_from(argv)?;
    assert_eq!(parsed.instance, "botge");
  }
  Ok(())
}

#[test]
fn cli_parses_pqc_subcommands_and_flags() -> Result<()> {
  for argv in [
    vec![
      "botge-control",
      "backup",
      "/tmp/out",
      "--pqc",
      "--pqc-recipient",
      "/tmp/kem.pub",
    ],
    vec![
      "botge-control",
      "restore",
      "/tmp/b1",
      "--pqc-key",
      "/tmp/kem.sec",
      "--pqc-signer",
      "/tmp/sig.pub",
    ],
    vec![
      "botge-control",
      "self-update",
      "--allow-legacy-unsigned",
      "--pqc-trust-store",
      "/tmp/trust.json",
    ],
    vec!["botge-control", "pqc", "keygen"],
    vec!["botge-control", "pqc", "key-inspect"],
    vec![
      "botge-control",
      "pqc",
      "keygen-release",
      "--public-out",
      "/tmp/pub",
      "--seed-out",
      "/tmp/seed",
    ],
    vec![
      "botge-control",
      "pqc",
      "sign-release",
      "--sums",
      "/tmp/SHA256SUMS",
      "--out",
      "/tmp/SHA256SUMS.pqc.sig",
    ],
    vec!["botge-control", "pqc", "audit-init"],
    vec!["botge-control", "pqc", "audit-verify"],
  ] {
    let parsed = Cli::try_parse_from(argv)?;
    assert_eq!(parsed.instance, "botge");
  }
  Ok(())
}

#[test]
fn cli_service_enums_convert_to_control_types() {
  assert_eq!(
    DeployService::from(CliDeployService::Botge),
    DeployService::Botge
  );
  assert_eq!(
    DeployService::from(CliDeployService::Quantum),
    DeployService::Quantum
  );
  assert_eq!(
    DeployService::from(CliDeployService::Chemistry),
    DeployService::Chemistry
  );
  assert_eq!(
    DeployService::from(CliDeployService::Analysis),
    DeployService::Analysis
  );
  assert_eq!(
    DeployService::from(CliDeployService::Robotics),
    DeployService::Robotics
  );
  assert_eq!(
    DeployService::from(CliDeployService::Orbital),
    DeployService::Orbital
  );
  assert_eq!(LogService::from(CliLogService::Nginx), LogService::Nginx);
  assert_eq!(LogService::from(CliLogService::Botge), LogService::Botge);
  assert_eq!(
    LogService::from(CliLogService::Quantum),
    LogService::Quantum
  );
  assert_eq!(
    LogService::from(CliLogService::Chemistry),
    LogService::Chemistry
  );
  assert_eq!(
    LogService::from(CliLogService::Analysis),
    LogService::Analysis
  );
  assert_eq!(
    LogService::from(CliLogService::Robotics),
    LogService::Robotics
  );
  assert_eq!(
    LogService::from(CliLogService::Orbital),
    LogService::Orbital
  );
  assert_eq!(Stack::from(CliStack::Activity), Stack::Activity);
  assert_eq!(Stack::from(CliStack::Quantum), Stack::Quantum);
  assert_eq!(Stack::from(CliStack::Chemistry), Stack::Chemistry);
  assert_eq!(Stack::from(CliStack::Analysis), Stack::Analysis);
  assert_eq!(Stack::from(CliStack::Robotics), Stack::Robotics);
  assert_eq!(Stack::from(CliStack::Orbital), Stack::Orbital);
}
