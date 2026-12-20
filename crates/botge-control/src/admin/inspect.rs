//! Host and container diagnostics (`inspect`).

use std::path::Path;

use crate::{
  admin::{pqc, rootless_env},
  compose::compose_files,
  config::InstanceConfig,
  runner::{CommandRunner, CommandSpec},
  state::ControlState,
};

/// Result of one diagnostic check executed by `inspect`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InspectCheck {
  /// Human-readable check label.
  pub label: String,
  /// Whether the check succeeded.
  pub ok: bool,
  /// Captured output or error summary.
  pub output: String,
}

/// Runs all diagnostic checks for `config`, continuing even when individual checks fail.
pub async fn run_inspect(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
) -> Vec<InspectCheck> {
  run_inspect_with_pqc(runner, config, None).await
}

/// Runs all diagnostic checks for `config`, plus `state.chain.json` verification when present.
pub async fn run_inspect_with_pqc(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
  config_dir: Option<&Path>,
) -> Vec<InspectCheck> {
  let socket_unit = format!("botge-control-{}.socket", config.name);
  let service_pattern = format!("botge-control-{}@*.service", config.name);
  let machine = format!("{}@.host", config.user);
  let env = rootless_env(config);

  let mut ps_args = vec!["compose".to_owned()];
  let mut logs_args = vec!["compose".to_owned()];
  for file in compose_files(config) {
    let f = file.display().to_string();
    ps_args.extend(["-f".to_owned(), f.clone()]);
    logs_args.extend(["-f".to_owned(), f]);
  }
  ps_args.extend(["ps".to_owned(), "-a".to_owned()]);
  logs_args.extend([
    "logs".to_owned(),
    "--no-color".to_owned(),
    "--tail".to_owned(),
    "100".to_owned(),
    "botge".to_owned(),
  ]);

  let mut ps_spec = CommandSpec::new("docker")
    .args(ps_args)
    .cwd(&config.app_dir);
  ps_spec.env.clone_from(&env);

  let mut logs_spec = CommandSpec::new("docker")
    .args(logs_args)
    .cwd(&config.app_dir);
  logs_spec.env = env;

  let specs = [
    (
      "Control socket status",
      CommandSpec::new("systemctl").args(["--no-pager", "status", &socket_unit]),
    ),
    (
      "Recent control handler logs",
      CommandSpec::new("journalctl").args(["-u", &service_pattern, "-n", "100", "--no-pager"]),
    ),
    (
      "Rootless Docker status",
      CommandSpec::new("systemctl").args([
        "--user",
        "--machine",
        &machine,
        "--no-pager",
        "status",
        "docker.service",
      ]),
    ),
    ("Compose container status", ps_spec),
    ("Recent Botge logs", logs_spec),
  ];

  let mut checks = Vec::with_capacity(specs.len() + 1);
  for (label, spec) in specs {
    match runner.run(&spec).await {
      Ok(out) => checks.push(InspectCheck {
        label: label.to_owned(),
        ok: out.is_success(),
        output: format!("{}{}", out.stdout, out.stderr),
      }),
      Err(err) => checks.push(InspectCheck {
        label: label.to_owned(),
        ok: false,
        output: err.to_string(),
      }),
    }
  }

  let state_path = config.app_dir.join("state.json");
  let state_check = match ControlState::load(&state_path) {
    Ok(state) => InspectCheck {
      label: "State file consistency".to_owned(),
      ok: true,
      output: format!(
        "Loaded state.json ({} tracked service(s)).",
        state.services.len()
      ),
    },
    Err(err) => InspectCheck {
      label: "State file consistency".to_owned(),
      ok: false,
      output: err.to_string(),
    },
  };
  checks.push(state_check);
  if let Some(cfg_dir) = config_dir
    && let Some(audit_check) = audit_chain_check(cfg_dir, config)
  {
    checks.push(audit_check);
  }
  checks
}

/// Verifies `<app_dir>/state.chain.json` when present and returns a diagnostic check result.
fn audit_chain_check(config_dir: &Path, config: &InstanceConfig) -> Option<InspectCheck> {
  if !pqc::audit_chain_path(&config.app_dir).exists() {
    return None;
  }
  Some(match pqc::run_audit_verify(config_dir, config) {
    Ok(count) => InspectCheck {
      label: "PQC state audit chain".to_owned(),
      ok: true,
      output: format!("Verified state.chain.json ({count} entries)."),
    },
    Err(err) => InspectCheck {
      label: "PQC state audit chain".to_owned(),
      ok: false,
      output: err.to_string(),
    },
  })
}

#[cfg(test)]
#[path = "inspect_tests.rs"]
mod tests;
