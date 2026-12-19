//! Declarative Compose overlay stack management (`activity`, `quantum`, `chemistry`, `analysis`, `robotics`, `orbital`).

use std::{
  fs,
  os::unix::fs::PermissionsExt as _,
  path::{Path, PathBuf},
};

use anyhow::{Context as _, Result, ensure};

use crate::{
  DeployService, Stack,
  admin::runuser_docker_spec,
  compose::{compose_env, compose_files},
  config::InstanceConfig,
  runner::{CommandRunner, run_checked},
  state::ControlState,
  templates,
};

/// File mode for non-secret managed Compose and config files.
const MANAGED_FILE_MODE: u32 = 0o644;

/// File mode for operator `.env` secrets file.
const ENV_FILE_MODE: u32 = 0o600;

/// Directory mode for `nginx` subdirectory.
const NGINX_DIR_MODE: u32 = 0o755;

/// Enables `stack` in `config_path`, synchronizes embedded Compose files, and gives a sidecar
/// stack its bearer secret in `.env` if it has none.
///
/// # Errors
///
/// Returns an error if loading, saving, or syncing stack files fails.
pub fn enable_stack(config_path: &Path, stack: Stack) -> Result<InstanceConfig> {
  let mut config = InstanceConfig::load(config_path)?;
  if !config.stacks.contains(&stack) {
    config.stacks.push(stack);
    config.save_atomic(config_path)?;
  }
  sync_stack_files(&config)?;
  if let Some(name) = stack_secret(stack) {
    ensure_secret(&config.app_dir.join(".env"), name)?;
  }
  Ok(config)
}

/// The value `line` assigns with `prefix` (`NAME=`), if it is that assignment.
fn assigned<'line>(line: &'line str, prefix: &str) -> Option<&'line str> {
  line.trim_start().strip_prefix(prefix).map(str::trim)
}

/// The bearer secret a sidecar `stack` requires, shared by the sidecar and Botge through `.env`.
const fn stack_secret(stack: Stack) -> Option<&'static str> {
  match stack {
    Stack::Activity => None,
    Stack::Quantum => Some("BOTGE_QUANTUM_SECRET"),
    Stack::Chemistry => Some("BOTGE_CHEMISTRY_SECRET"),
    Stack::Analysis => Some("BOTGE_ANALYSIS_SECRET"),
    Stack::Robotics => Some("BOTGE_ROBOTICS_SECRET"),
    Stack::Orbital => Some("BOTGE_ORBITAL_SECRET"),
  }
}

/// Gives `name` a random 256-bit hex value in the `.env` at `env_path` unless it already has a
/// non-blank one. A blank `name=` line is replaced; otherwise the value is appended.
///
/// # Errors
///
/// Returns an error if `.env` cannot be read or written, or the system has no randomness.
pub fn ensure_secret(env_path: &Path, name: &str) -> Result<()> {
  let text = fs::read_to_string(env_path).context("Failed to read .env.")?;
  let prefix = format!("{name}=");
  let value = |line| assigned(line, &prefix);
  if text
    .lines()
    .filter_map(value)
    .any(|value| !value.is_empty())
  {
    return Ok(());
  }
  let mut bytes = [0_u8; 32];
  fs::File::open("/dev/urandom")
    .and_then(|mut random| std::io::Read::read_exact(&mut random, &mut bytes))
    .context("Failed to read /dev/urandom.")?;
  let line = format!("{prefix}{}", hex::encode(bytes));
  let mut lines: Vec<String> = text
    .lines()
    .filter(|line| value(line).is_none())
    .map(str::to_owned)
    .collect();
  lines.push(line);
  let mut updated = lines.join("\n");
  updated.push('\n');
  crate::write_atomic(env_path, updated.as_bytes(), ENV_FILE_MODE)
}

/// Returns the sidecar service a stack runs as its own container, if any.
const fn stack_service(stack: Stack) -> Option<DeployService> {
  match stack {
    Stack::Activity => None,
    Stack::Quantum => Some(DeployService::Quantum),
    Stack::Chemistry => Some(DeployService::Chemistry),
    Stack::Analysis => Some(DeployService::Analysis),
    Stack::Robotics => Some(DeployService::Robotics),
    Stack::Orbital => Some(DeployService::Orbital),
  }
}

/// Stops and removes the containers of an enabled sidecar `stack` before it is disabled.
///
/// Does nothing for a stack that is not enabled or that runs no container of its own.
///
/// # Errors
///
/// Returns an error if `state.json` cannot be read or `docker compose rm` fails; the stack then
/// stays enabled.
pub async fn stop_stack_containers(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
  stack: Stack,
) -> Result<()> {
  let Some(service) = stack_service(stack).filter(|_| config.stacks.contains(&stack)) else {
    return Ok(());
  };
  let state = ControlState::load(&config.app_dir.join("state.json"))?;
  let mut args = vec!["compose".to_owned()];
  for file in compose_files(config) {
    args.push("-f".to_owned());
    args.push(file.display().to_string());
  }
  args.extend(["rm", "--stop", "--force", service.compose_service()].map(str::to_owned));
  let env = compose_env(config, &state, None);
  run_checked(runner, &runuser_docker_spec(config, &env, args))
    .await
    .with_context(|| format!("Could not stop the {stack} containers; the stack stays enabled."))?;
  Ok(())
}

/// Stops and removes `stack`'s containers, then disables it in `config_path` and synchronizes
/// embedded Compose files.
///
/// # Errors
///
/// Returns an error if loading, stopping containers, saving, or syncing stack files fails.
pub async fn disable_stack(
  runner: &impl CommandRunner,
  config_path: &Path,
  stack: Stack,
) -> Result<InstanceConfig> {
  let mut config = InstanceConfig::load(config_path)?;
  stop_stack_containers(runner, &config, stack).await?;
  let before = config.stacks.len();
  config.stacks.retain(|item| *item != stack);
  if config.stacks.len() != before {
    config.save_atomic(config_path)?;
  }
  sync_stack_files(&config)?;
  Ok(config)
}

/// Writes canonical Compose/nginx files and scaffolds missing `.env` / `botge.config.json`.
///
/// Never overwrites operator-owned `compose.override.yaml`, `.env`, or `botge.config.json`.
///
/// # Errors
///
/// Returns an error if directory creation or file writing fails.
pub fn sync_stack_files(config: &InstanceConfig) -> Result<Vec<PathBuf>> {
  fs::create_dir_all(&config.app_dir).context("Failed to create app_dir.")?;
  let nginx_dir = config.app_dir.join("nginx");
  fs::create_dir_all(&nginx_dir).context("Failed to create nginx dir.")?;
  ensure!(
    !fs::symlink_metadata(&nginx_dir)?.file_type().is_symlink(),
    "nginx path must not be a symlink."
  );
  fs::set_permissions(&nginx_dir, fs::Permissions::from_mode(NGINX_DIR_MODE))?;

  let mut entries: Vec<(PathBuf, &str, u32)> = vec![
    (
      config.app_dir.join("compose.yaml"),
      templates::COMPOSE_BASE,
      MANAGED_FILE_MODE,
    ),
    (
      nginx_dir.join("botge-nginx.conf"),
      templates::NGINX_CONF,
      MANAGED_FILE_MODE,
    ),
  ];

  for stack in &config.stacks {
    entries.push((
      config.app_dir.join(stack.compose_file()),
      templates::stack_template(*stack),
      MANAGED_FILE_MODE,
    ));
  }

  let env_path = config.app_dir.join(".env");
  if !env_path.exists() {
    entries.push((env_path, templates::ENV_EXAMPLE, ENV_FILE_MODE));
  }

  let botge_cfg_path = config.app_dir.join("botge.config.json");
  if !botge_cfg_path.exists() {
    entries.push((botge_cfg_path, templates::CONFIG_EXAMPLE, MANAGED_FILE_MODE));
  }

  let mut written = Vec::with_capacity(entries.len());
  for (path, content, mode) in entries {
    crate::write_atomic(&path, content.as_bytes(), mode)?;
    written.push(path);
  }

  Ok(written)
}

#[cfg(test)]
#[path = "stack_tests.rs"]
mod tests;
