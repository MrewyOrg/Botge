//! Declarative Compose overlay stack management (`activity`, `quantum`, `chemistry`).

use std::{
  fs,
  os::unix::fs::PermissionsExt as _,
  path::{Path, PathBuf},
};

use anyhow::{Context as _, Result, ensure};

use crate::{Stack, config::InstanceConfig, templates};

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

/// Disables `stack` in `config_path` and synchronizes embedded Compose files.
///
/// # Errors
///
/// Returns an error if loading, saving, or syncing stack files fails.
pub fn disable_stack(config_path: &Path, stack: Stack) -> Result<InstanceConfig> {
  let mut config = InstanceConfig::load(config_path)?;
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
