//! `clap` command-line interface definitions for `botge-control`.

use std::path::PathBuf;

use clap::{Args, Parser, Subcommand, ValueEnum};

use crate::{DeployService, ImageDigest, InstanceName, LogService, Stack};

/// CLI service argument for `deploy` and `rollback`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum CliDeployService {
  /// Main Rust Discord bot container.
  Botge,
  /// Optional Q# quantum emote sidecar.
  Quantum,
  /// Optional `RDKit` chemistry sidecar.
  Chemistry,
  /// Optional harmonic path-integral analysis sidecar.
  Analysis,
  /// Optional `MuJoCo` emote-compose sidecar.
  Robotics,
  /// Optional chaotic planar three-body `LogH` sidecar.
  Orbital,
}

impl From<CliDeployService> for DeployService {
  fn from(value: CliDeployService) -> Self {
    match value {
      CliDeployService::Botge => Self::Botge,
      CliDeployService::Quantum => Self::Quantum,
      CliDeployService::Chemistry => Self::Chemistry,
      CliDeployService::Analysis => Self::Analysis,
      CliDeployService::Robotics => Self::Robotics,
      CliDeployService::Orbital => Self::Orbital,
    }
  }
}

/// CLI service argument for `logs`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum CliLogService {
  /// Main Rust Discord bot container.
  Botge,
  /// Optional Q# quantum emote sidecar.
  Quantum,
  /// Optional `RDKit` chemistry sidecar.
  Chemistry,
  /// Optional harmonic path-integral analysis sidecar.
  Analysis,
  /// Optional `MuJoCo` emote-compose sidecar.
  Robotics,
  /// Optional chaotic planar three-body `LogH` sidecar.
  Orbital,
  /// Internal nginx media cache container.
  Nginx,
}

impl From<CliLogService> for LogService {
  fn from(value: CliLogService) -> Self {
    match value {
      CliLogService::Botge => Self::Botge,
      CliLogService::Quantum => Self::Quantum,
      CliLogService::Chemistry => Self::Chemistry,
      CliLogService::Analysis => Self::Analysis,
      CliLogService::Robotics => Self::Robotics,
      CliLogService::Orbital => Self::Orbital,
      CliLogService::Nginx => Self::Nginx,
    }
  }
}

/// CLI stack argument for `setup` and `stack`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum CliStack {
  /// Loopback Activity HTTP API binding.
  Activity,
  /// Q# quantum emote sidecar.
  Quantum,
  /// `RDKit` chemistry sidecar.
  Chemistry,
  /// Harmonic path-integral analysis sidecar.
  Analysis,
  /// `MuJoCo` emote-compose sidecar.
  Robotics,
  /// Chaotic planar three-body `LogH` sidecar.
  Orbital,
}

impl From<CliStack> for Stack {
  fn from(value: CliStack) -> Self {
    match value {
      CliStack::Activity => Self::Activity,
      CliStack::Quantum => Self::Quantum,
      CliStack::Chemistry => Self::Chemistry,
      CliStack::Analysis => Self::Analysis,
      CliStack::Robotics => Self::Robotics,
      CliStack::Orbital => Self::Orbital,
    }
  }
}

/// Rootless Docker host control plane for Botge.
#[derive(Debug, Parser)]
#[command(name = "botge-control", version, about)]
pub struct Cli {
  /// Target instance name (defaults to `botge`).
  #[arg(long, global = true, default_value = "botge")]
  pub instance: String,

  /// Override the Unix control socket path (falls back to `BOTGE_CONTROL_SOCKET`).
  #[arg(long, global = true)]
  pub socket: Option<PathBuf>,

  /// Emit raw NDJSON messages for socket commands.
  #[arg(long, global = true)]
  pub json: bool,

  /// Subcommand to execute.
  #[command(subcommand)]
  pub command: Command,
}

/// Top-level `botge-control` subcommands.
#[derive(Debug, Subcommand)]
pub enum Command {
  /// Start or reconcile the Compose stack over the control socket.
  Up,
  /// Stop the Compose stack over the control socket.
  Stop,
  /// Deploy a service (digest-pinned by default) over the control socket.
  Deploy(DeployArgs),
  /// Roll back a service to its previous verified digest over the control socket.
  Rollback(RollbackArgs),
  /// Query container health and pinned digests over the control socket.
  Status,
  /// Stream bounded container logs over the control socket.
  Logs(LogsArgs),
  /// Prune unused Botge images not in running containers or rollback history.
  Prune,
  /// Systemd socket-activated server entrypoint (`Accept=yes`).
  Serve(ServeArgs),
  /// Provision a Debian/Ubuntu host with rootless Docker and systemd units (root only).
  Setup(SetupArgs),
  /// Remove an instance's systemd units, rootless Docker, user, and config (root only).
  Teardown(TeardownArgs),
  /// Manage optional Compose overlay stacks (`activity`, `quantum`, `chemistry`, `analysis`, `robotics`, `orbital`) (root only).
  Stack {
    /// Stack action.
    #[command(subcommand)]
    action: StackCommand,
  },
  /// Manage `<name>_trigger` socket access group membership (root only).
  Access {
    /// Access action.
    #[command(subcommand)]
    action: AccessCommand,
  },
  /// Run host, systemd, Docker, and state diagnostics (root only).
  Inspect,
  /// Create a verified offline backup of `botge.redb` (root only).
  Backup(BackupArgs),
  /// Restore `botge.redb` from a verified backup directory (root only).
  Restore(RestoreArgs),
  /// Import a legacy data directory into `botge-data` (root only).
  ImportData(ImportDataArgs),
  /// Update `botge-control` from GitHub Packages (GHCR) with SHA-256 and attestation checks (root only).
  SelfUpdate(SelfUpdateArgs),
  /// Re-render and reload systemd units for all configured instances (root only).
  RefreshUnits,
}

/// Arguments for `deploy`.
#[derive(Debug, Args)]
pub struct DeployArgs {
  /// Service to deploy.
  pub service: CliDeployService,
  /// Immutable `sha256:...` digest; defaults to the pinned digest.
  pub digest: Option<String>,
}

/// Arguments for `rollback`.
#[derive(Debug, Args)]
pub struct RollbackArgs {
  /// Service to roll back.
  pub service: CliDeployService,
  /// A `sha256:...` digest from the rollback history; defaults to the next older one.
  #[arg(long)]
  pub to: Option<String>,
}

/// Arguments for `logs`.
#[derive(Debug, Args)]
pub struct LogsArgs {
  /// Service whose logs to stream.
  pub service: CliLogService,
  /// Trailing line count (`1..=500`).
  #[arg(long)]
  pub lines: Option<u16>,
}

/// Arguments for `serve`.
#[derive(Debug, Args)]
pub struct ServeArgs {
  /// Instance name served by this systemd unit.
  #[arg(long)]
  pub instance: String,
}

/// Arguments for `setup`.
#[derive(Debug, Args)]
pub struct SetupArgs {
  /// Instance name to provision.
  pub name: String,
  /// Optional explicit UID for the control user.
  #[arg(long)]
  pub uid: Option<u32>,
  /// Optional Compose overlay stacks to enable.
  #[arg(long, value_delimiter = ',')]
  pub stacks: Vec<CliStack>,
}

/// Arguments for `teardown`.
#[derive(Debug, Args)]
pub struct TeardownArgs {
  /// Instance name to remove.
  pub name: String,
  /// Non-interactive confirmation (`--yes DELETE`).
  #[arg(long)]
  pub yes: Option<String>,
}

/// Subcommands under `stack`.
#[derive(Debug, Subcommand)]
pub enum StackCommand {
  /// Enable an optional Compose overlay stack.
  Enable {
    /// Stack to enable.
    stack: CliStack,
  },
  /// Disable an optional Compose overlay stack.
  Disable {
    /// Stack to disable.
    stack: CliStack,
  },
  /// Re-sync embedded Compose and nginx templates without overwriting operator files.
  Sync,
  /// List currently enabled overlay stacks.
  List,
}

/// Subcommands under `access`.
#[derive(Debug, Subcommand)]
pub enum AccessCommand {
  /// Grant a local/SSH account socket access.
  Grant {
    /// Linux username to add.
    username: String,
  },
  /// Revoke a local/SSH account's socket access.
  Revoke {
    /// Linux username to remove.
    username: String,
  },
  /// List accounts with socket access.
  List,
}

/// Arguments for `backup`.
#[derive(Debug, Args)]
pub struct BackupArgs {
  /// New destination directory to create.
  pub dest_dir: PathBuf,
}

/// Arguments for `restore`.
#[derive(Debug, Args)]
pub struct RestoreArgs {
  /// Verified backup directory containing `botge.redb` and `SHA256SUMS`.
  pub backup_dir: PathBuf,
  /// Start `botge` automatically after restoring.
  #[arg(long)]
  pub start: bool,
}

/// Arguments for `import-data`.
#[derive(Debug, Args)]
pub struct ImportDataArgs {
  /// Existing data directory to import.
  pub source_dir: PathBuf,
}

/// Arguments for `self-update`.
#[derive(Debug, Args)]
pub struct SelfUpdateArgs {
  /// Optional release tag (defaults to latest).
  #[arg(long)]
  pub version: Option<String>,
}

/// Parses an instance name string.
///
/// # Errors
///
/// Returns an error if `raw` is not a valid [`InstanceName`].
pub fn parse_instance(raw: &str) -> anyhow::Result<InstanceName> {
  InstanceName::parse(raw)
}

/// Parses an optional `sha256:...` digest string.
///
/// # Errors
///
/// Returns an error if `raw` is `Some` and not a valid [`ImageDigest`].
pub fn parse_optional_digest(raw: Option<&str>) -> anyhow::Result<Option<ImageDigest>> {
  raw.map(ImageDigest::parse).transpose()
}

#[cfg(test)]
#[path = "cli_tests.rs"]
mod tests;
