//! Mockable OS environment and subprocess execution traits.

use std::{
  collections::BTreeMap,
  fs,
  path::PathBuf,
  process::Stdio,
  time::{SystemTime, UNIX_EPOCH},
};

use anyhow::{Context as _, Result};
use tokio::process::Command;

/// Specification for an external command invocation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommandSpec {
  /// Executable name or path.
  pub program: String,
  /// Command-line arguments.
  pub args: Vec<String>,
  /// Optional working directory.
  pub cwd: Option<PathBuf>,
  /// Additional environment variables to set.
  pub env: BTreeMap<String, String>,
}

impl CommandSpec {
  /// Creates a new [`CommandSpec`] for `program`.
  #[must_use]
  pub fn new(program: impl Into<String>) -> Self {
    Self {
      program: program.into(),
      args: Vec::new(),
      cwd: None,
      env: BTreeMap::new(),
    }
  }

  /// Appends command-line arguments and returns the updated spec.
  #[must_use]
  pub fn args<I, S>(mut self, args: I) -> Self
  where
    I: IntoIterator<Item = S>,
    S: Into<String>,
  {
    self.args.extend(args.into_iter().map(Into::into));
    self
  }

  /// Sets the working directory and returns the updated spec.
  #[must_use]
  pub fn cwd(mut self, dir: impl Into<PathBuf>) -> Self {
    self.cwd = Some(dir.into());
    self
  }

  /// Inserts an environment variable and returns the updated spec.
  #[must_use]
  pub fn env(mut self, key: impl Into<String>, value: impl Into<String>) -> Self {
    self.env.insert(key.into(), value.into());
    self
  }
}

/// Captured output from running a [`CommandSpec`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommandOutput {
  /// Process exit code (`-1` when terminated by signal).
  pub status_code: i32,
  /// Decoded UTF-8 standard output.
  pub stdout: String,
  /// Decoded UTF-8 standard error.
  pub stderr: String,
}

impl CommandOutput {
  /// Returns `true` when the command exited with status `0`.
  #[must_use]
  pub const fn is_success(&self) -> bool {
    self.status_code == 0
  }
}

/// Asynchronous subprocess execution capability (mockable in tests).
pub trait CommandRunner: Send + Sync {
  /// Executes `spec` and returns its exit code and captured output.
  fn run(&self, spec: &CommandSpec) -> impl Future<Output = Result<CommandOutput>> + Send;
}

/// Live subprocess runner backed by `tokio::process::Command`.
#[derive(Debug, Default, Clone, Copy)]
pub struct SystemRunner;

impl CommandRunner for SystemRunner {
  async fn run(&self, spec: &CommandSpec) -> Result<CommandOutput> {
    let mut cmd = Command::new(&spec.program);
    cmd.args(&spec.args);
    cmd.stdin(Stdio::null());
    if let Some(dir) = &spec.cwd {
      cmd.current_dir(dir);
    }
    if !spec.env.is_empty() {
      cmd.envs(&spec.env);
    }
    let output = cmd
      .output()
      .await
      .with_context(|| format!("Failed to spawn command: {}", spec.program))?;
    Ok(CommandOutput {
      status_code: output.status.code().unwrap_or(-1),
      stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
      stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    })
  }
}

/// Parsed fields from `/etc/os-release`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OsRelease {
  /// Distribution ID (e.g. `debian` or `ubuntu`).
  pub id: String,
  /// Distribution version ID (e.g. `12`, `13`, `24.04`).
  pub version_id: String,
  /// Distribution release codename (e.g. `bookworm`, `trixie`, `noble`).
  pub version_codename: String,
}

impl OsRelease {
  /// Returns `true` for supported Debian 12/13 and Ubuntu 24.04 hosts.
  #[must_use]
  pub fn is_supported(&self) -> bool {
    match self.id.as_str() {
      "debian" => matches!(self.version_id.as_str(), "12" | "13"),
      "ubuntu" => self.version_id == "24.04",
      _ => false,
    }
  }
}

/// Parses `ID`, `VERSION_ID`, and `VERSION_CODENAME` from `/etc/os-release` text.
///
/// # Errors
///
/// Returns an error if any required field is missing or empty.
pub fn parse_os_release(content: &str) -> Result<OsRelease> {
  let mut id = None;
  let mut version_id = None;
  let mut version_codename = None;
  for line in content.lines() {
    let trimmed = line.trim();
    if trimmed.is_empty() || trimmed.starts_with('#') {
      continue;
    }
    if let Some((key, raw_val)) = trimmed.split_once('=') {
      let val = raw_val
        .trim()
        .trim_matches('"')
        .trim_matches('\'')
        .to_owned();
      match key.trim() {
        "ID" => id = Some(val),
        "VERSION_ID" => version_id = Some(val),
        "VERSION_CODENAME" => version_codename = Some(val),
        _ => {}
      }
    }
  }
  let id = id
    .filter(|val| !val.is_empty())
    .context("Missing ID in /etc/os-release.")?;
  let version_id = version_id
    .filter(|val| !val.is_empty())
    .context("Missing VERSION_ID in /etc/os-release.")?;
  let version_codename = version_codename
    .filter(|val| !val.is_empty())
    .context("Missing VERSION_CODENAME in /etc/os-release.")?;
  Ok(OsRelease {
    id,
    version_id,
    version_codename,
  })
}

/// Parses the effective UID (second column of `Uid:`) from Linux `/proc/self/status`.
///
/// # Errors
///
/// Returns an error if the `Uid:` line is absent or malformed.
pub fn parse_proc_status_uid(content: &str) -> Result<u32> {
  for line in content.lines() {
    if let Some(rest) = line.strip_prefix("Uid:") {
      let mut parts = rest.split_whitespace();
      let _real = parts.next();
      let effective = parts
        .next()
        .context("Missing effective UID column in /proc/self/status.")?;
      return effective
        .parse::<u32>()
        .context("Invalid effective UID in /proc/self/status.");
    }
  }
  anyhow::bail!("Missing Uid: line in /proc/self/status.")
}

/// Host environment capability (mockable in tests).
pub trait SysEnv: Send + Sync {
  /// Returns the current process's effective UID.
  fn effective_uid(&self) -> impl Future<Output = Result<u32>> + Send;

  /// Reads and parses `/etc/os-release`.
  fn os_release(&self) -> impl Future<Output = Result<OsRelease>> + Send;

  /// Returns the current Unix timestamp in seconds.
  fn now_unix(&self) -> u64;
}

/// Live host environment reader.
#[derive(Debug, Default, Clone, Copy)]
pub struct SystemEnv;

impl SysEnv for SystemEnv {
  #[cfg(target_os = "linux")]
  fn effective_uid(&self) -> impl Future<Output = Result<u32>> + Send {
    std::future::ready(
      fs::read_to_string("/proc/self/status")
        .context("Failed to read /proc/self/status.")
        .and_then(|raw| parse_proc_status_uid(&raw)),
    )
  }

  #[cfg(not(target_os = "linux"))]
  async fn effective_uid(&self) -> Result<u32> {
    let output = SystemRunner
      .run(&CommandSpec::new("id").args(["-u"]))
      .await?;
    anyhow::ensure!(output.is_success(), "id -u failed.");
    output
      .stdout
      .trim()
      .parse::<u32>()
      .context("Invalid UID from id -u.")
  }

  fn os_release(&self) -> impl Future<Output = Result<OsRelease>> + Send {
    std::future::ready(read_os_release_from(std::path::Path::new(
      "/etc/os-release",
    )))
  }

  fn now_unix(&self) -> u64 {
    SystemTime::now()
      .duration_since(UNIX_EPOCH)
      .map_or(0, |duration| duration.as_secs())
  }
}

/// Reads and parses an `os-release` file at `path`.
///
/// # Errors
///
/// Returns an error if reading or parsing `path` fails.
pub fn read_os_release_from(path: &std::path::Path) -> Result<OsRelease> {
  let raw = fs::read_to_string(path).context("Failed to read os-release file.")?;
  parse_os_release(&raw)
}

/// Runs `spec` via `runner` and returns an error if spawning fails or the exit code is nonzero.
///
/// # Errors
///
/// Returns an error if spawning fails or the command exits with a nonzero status code.
pub(crate) async fn run_checked(
  runner: &impl CommandRunner,
  spec: &CommandSpec,
) -> Result<CommandOutput> {
  let out = runner.run(spec).await?;
  anyhow::ensure!(
    out.is_success(),
    "{} {:?} failed (exit {}): {}",
    spec.program,
    spec.args,
    out.status_code,
    out.stderr.trim()
  );
  Ok(out)
}

/// Runs each [`CommandSpec`] in `specs` sequentially, stopping on the first failure.
///
/// # Errors
///
/// Returns an error if any command fails to spawn or exits with a nonzero status code.
pub(crate) async fn run_all_checked(
  runner: &impl CommandRunner,
  specs: &[CommandSpec],
) -> Result<()> {
  for spec in specs {
    let _out = run_checked(runner, spec).await?;
  }
  Ok(())
}

#[cfg(test)]
#[path = "runner_tests.rs"]
mod tests;
