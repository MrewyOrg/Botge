//! Socket access group (`<name>_trigger`) management.

use anyhow::{Result, ensure};

use crate::{
  config::InstanceConfig,
  runner::{CommandRunner, CommandSpec},
};

/// Maximum Linux username length supported by `validate_username`.
const MAX_USERNAME_LEN: usize = 32;

/// Validates a Linux account username (`^[a-z_][a-z0-9_-]{0,31}$`).
///
/// # Errors
///
/// Returns an error if `username` is empty, longer than 32 bytes, or has invalid characters.
pub fn validate_username(username: &str) -> Result<()> {
  ensure!(
    username.len() <= MAX_USERNAME_LEN,
    "Username must be at most {MAX_USERNAME_LEN} characters."
  );
  let mut bytes = username.bytes();
  let Some(first) = bytes.next() else {
    anyhow::bail!("Username must not be empty.");
  };
  ensure!(
    first.is_ascii_lowercase() || first == b'_',
    "Username must start with a lowercase ASCII letter or underscore."
  );
  ensure!(
    bytes.all(|byte| {
      byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'_' || byte == b'-'
    }),
    "Username contains unsupported characters."
  );
  Ok(())
}

/// Grants `username` access to `config`'s control socket group.
///
/// # Errors
///
/// Returns an error if `username` is invalid or `gpasswd -a` fails.
pub async fn grant_access(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
  username: &str,
) -> Result<()> {
  validate_username(username)?;
  let spec = CommandSpec::new("gpasswd").args(["-a", username, &config.group]);
  let out = runner.run(&spec).await?;
  ensure!(out.is_success(), "gpasswd -a failed: {}", out.stderr.trim());
  Ok(())
}

/// Revokes `username`'s membership in `config`'s control socket group.
///
/// # Errors
///
/// Returns an error if `username` is invalid or `gpasswd -d` fails.
pub async fn revoke_access(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
  username: &str,
) -> Result<()> {
  validate_username(username)?;
  let spec = CommandSpec::new("gpasswd").args(["-d", username, &config.group]);
  let out = runner.run(&spec).await?;
  ensure!(out.is_success(), "gpasswd -d failed: {}", out.stderr.trim());
  Ok(())
}

/// Lists all accounts currently in `config`'s control socket group.
///
/// # Errors
///
/// Returns an error if `getent group` fails.
pub async fn list_access(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
) -> Result<Vec<String>> {
  let spec = CommandSpec::new("getent").args(["group", &config.group]);
  let out = runner.run(&spec).await?;
  ensure!(
    out.is_success(),
    "getent group {} failed: {}",
    config.group,
    out.stderr.trim()
  );
  let members = out
    .stdout
    .trim()
    .split(':')
    .nth(3)
    .unwrap_or_default()
    .split(',')
    .map(str::trim)
    .filter(|entry| !entry.is_empty())
    .map(str::to_owned)
    .collect();
  Ok(members)
}

#[cfg(test)]
#[path = "access_tests.rs"]
mod tests;
