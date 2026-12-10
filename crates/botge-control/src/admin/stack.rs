//! Declarative Compose overlay stack management (`activity`, `quantum`, `chemistry`).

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

/// Enables `stack` in `config_path` and synchronizes embedded Compose files.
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
  Ok(config)
}

/// Returns the sidecar service a stack runs as its own container, if any.
const fn stack_service(stack: Stack) -> Option<DeployService> {
  match stack {
    Stack::Activity => None,
    Stack::Quantum => Some(DeployService::Quantum),
    Stack::Chemistry => Some(DeployService::Chemistry),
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
