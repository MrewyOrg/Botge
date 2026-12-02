//! Instance removal (`teardown`) with explicit `DELETE` confirmation.

use std::fs;

use anyhow::{Result, ensure};

use crate::{
  admin::{HostPaths, config_path_for, ensure_root},
  config::InstanceConfig,
  runner::{CommandRunner, CommandSpec, SysEnv, run_checked},
};

/// Removes the instance's systemd units, rootless Docker services, Linux user/groups, and config.
///
/// # Errors
///
/// Returns an error if not root, confirmation is not `"DELETE"`, or any cleanup step fails.
pub async fn run_teardown(
  runner: &impl CommandRunner,
  env: &impl SysEnv,
  paths: &HostPaths,
  config: &InstanceConfig,
  confirmation: &str,
) -> Result<()> {
  ensure_root(env).await?;
  ensure!(
    confirmation == "DELETE",
    "Teardown cancelled: confirmation must be 'DELETE'."
  );

  let socket_unit = format!("botge-control-{}.socket", config.name);
  let service_glob = format!("botge-control-{}@*.service", config.name);
  let socket_file = paths.systemd_dir.join(&socket_unit);
  let service_file = paths
    .systemd_dir
    .join(format!("botge-control-{}@.service", config.name));

  if socket_file.exists() {
    let _out = runner
      .run(&CommandSpec::new("systemctl").args(["disable", "--now", &socket_unit]))
      .await?;
  }

  let units_out = runner
    .run(&CommandSpec::new("systemctl").args([
      "list-units",
      "--all",
      "--plain",
      "--no-legend",
      &service_glob,
    ]))
    .await?;
  for line in units_out.stdout.lines() {
    if let Some(unit) = line.split_whitespace().next() {
      let _stop = runner
        .run(&CommandSpec::new("systemctl").args(["stop", unit]))
        .await?;
    }
  }

  let user_check = runner
    .run(&CommandSpec::new("id").args(["-u", &config.user]))
    .await?;
  if user_check.is_success() {
    let uid = user_check.stdout.trim();
    let machine = format!("{}@.host", config.user);
    let user_svc = format!("user@{uid}.service");
    let mut specs = vec![
      CommandSpec::new("systemctl").args([
        "--user",
        "--machine",
        &machine,
        "disable",
        "--now",
        "docker.service",
      ]),
      CommandSpec::new("loginctl").args(["disable-linger", &config.user]),
      CommandSpec::new("loginctl").args(["terminate-user", &config.user]),
    ];
    if !uid.is_empty() {
      specs.push(CommandSpec::new("systemctl").args(["stop", &user_svc]));
    }
    for spec in specs {
      let _out = runner.run(&spec).await?;
    }
    run_checked(
      runner,
      &CommandSpec::new("userdel").args(["-r", &config.user]),
    )
    .await?;
  }

  for group in [&config.group, &config.user] {
    let grp = runner
      .run(&CommandSpec::new("getent").args(["group", group]))
      .await?;
    if grp.is_success() {
      let _gdel = runner
        .run(&CommandSpec::new("groupdel").args([group]))
        .await?;
    }
  }

  for file in [
    socket_file,
    service_file,
    config_path_for(&paths.config_dir, &config.name),
  ] {
    if file.exists() {
      fs::remove_file(&file)?;
    }
  }

  for spec in [
    CommandSpec::new("systemctl").args(["daemon-reload"]),
    CommandSpec::new("systemctl").args(["reset-failed"]),
  ] {
    let _out = runner.run(&spec).await?;
  }
  Ok(())
}

#[cfg(test)]
#[path = "teardown_tests.rs"]
mod tests;
