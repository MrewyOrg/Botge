//! CLI application dispatch, socket client formatting, and stdio stream adapter.

use std::{
  ffi::OsStr,
  io::{self, BufRead},
  os::{fd::AsFd as _, unix::net::UnixStream as StdUnixStream},
  path::{Path, PathBuf},
  time::Duration,
};

use anyhow::{Context as _, Result, ensure};
use tokio::io::{AsyncRead, AsyncWrite};

use crate::{
  InstanceName,
  admin::{
    HostPaths, access,
    backup::{self, PqcRestoreKeys},
    config_path_for, ensure_lock_owned, import, inspect, pqc, setup, stack, teardown,
    update::{self, LegacyUnsignedPolicy, PqcUpdatePolicy, ReleaseFetcher, UpdateRequest},
  },
  cli::{
    AccessCommand, Cli, Command, PqcCommand, StackCommand, parse_instance, parse_optional_digest,
  },
  client,
  compose::{ControlEngine, PeerInfo},
  config::InstanceConfig,
  lock::{ControlLock, LockMode, LockOutcome},
  protocol::{Operation, PROTOCOL_VERSION, Request, ResultStatus, ServerMessage},
  runner::{CommandOutput, CommandRunner, CommandSpec, OsRelease, SysEnv},
  server,
};

/// Takes the instance's control lock so a stack change cannot race a deploy over the socket.
///
/// # Errors
///
/// Returns an error if the config cannot be loaded, the lock is busy, or its ownership cannot be
/// set.
async fn lock_instance(runner: &impl CommandRunner, cfg_path: &Path) -> Result<ControlLock> {
  let cfg = InstanceConfig::load(cfg_path)?;
  let guard = match ControlLock::try_acquire(&cfg.lock_path, LockMode::Exclusive)? {
    LockOutcome::Acquired(guard) => guard,
    LockOutcome::Busy => anyhow::bail!("Another control operation is active."),
  };
  ensure_lock_owned(runner, &cfg).await?;
  Ok(guard)
}

/// Default timeout for client Unix socket operations (15 minutes).
const CLIENT_TIMEOUT: Duration = Duration::from_mins(15);

/// Serves a single NDJSON request over systemd socket-activated fd 0 (`StandardInput=socket`),
/// preserving `SO_PEERCRED` peer credentials and non-blocking async I/O.
///
/// # Errors
///
/// Returns an error if loading instance configuration, wrapping fd 0, or handling the stream fails.
#[cfg_attr(coverage_nightly, coverage(off))]
async fn serve_fd0<R: CommandRunner, E: SysEnv>(
  instance: &str,
  paths: &HostPaths,
  runner: &R,
  env: &E,
) -> Result<()> {
  let config = load_instance_config(instance, paths)?;
  let owned_fd = io::stdin()
    .as_fd()
    .try_clone_to_owned()
    .context("Failed to clone socket fd 0.")?;
  let std_stream = StdUnixStream::from(owned_fd);
  std_stream
    .set_nonblocking(true)
    .context("Failed to set socket fd 0 nonblocking.")?;
  let stream = tokio::net::UnixStream::from_std(std_stream)
    .context("Failed to wrap socket fd 0 in tokio::net::UnixStream.")?;
  let engine = ControlEngine::new(config, BorrowedRunner(runner), BorrowedEnv(env));
  server::handle_unix_stream(stream, &engine).await
}

/// Dispatches parsed [`Cli`] commands against injected host dependencies.
///
/// # Errors
///
/// Returns an error if configuration, socket communication, or administration execution fails.
pub async fn dispatch<R: CommandRunner, E: SysEnv, F: ReleaseFetcher>(
  cli: &Cli,
  paths: &HostPaths,
  runner: &R,
  env: &E,
  fetcher: &F,
) -> Result<()> {
  match &cli.command {
    Command::Serve(args) => serve_fd0(&args.instance, paths, runner, env).await,
    Command::Up
    | Command::Stop
    | Command::Deploy(_)
    | Command::Rollback(_)
    | Command::Status
    | Command::Logs(_)
    | Command::Prune => run_socket_command(cli).await,
    Command::Pqc {
      action: PqcCommand::KeygenRelease {
        public_out,
        seed_out,
      },
    } => run_keygen_release_cmd(public_out, seed_out.as_deref()),
    Command::Pqc {
      action: PqcCommand::SignRelease { sums, out },
    } => {
      let seed_env = std::env::var(pqc::RELEASE_SIGNING_KEY_ENV).ok();
      run_sign_release_cmd(sums, out, seed_env.as_deref())
    }
    _ => run_admin_command(cli, paths, runner, env, fetcher).await,
  }
}

/// Parses `instance` and loads its [`InstanceConfig`] from `paths.config_dir`.
///
/// # Errors
///
/// Returns an error if `instance` is invalid or reading/parsing the config file fails.
fn load_instance_config(instance: &str, paths: &HostPaths) -> Result<InstanceConfig> {
  let name = parse_instance(instance)?;
  InstanceConfig::load(&config_path_for(&paths.config_dir, &name))
}

/// Serves one systemd socket-activated request over `stream` for `instance`.
///
/// # Errors
///
/// Returns an error if `instance` is invalid, config loading fails, or stream I/O fails.
pub async fn serve_on_stream<R, E, S>(
  instance: &str,
  paths: &HostPaths,
  runner: &R,
  env: &E,
  stream: S,
) -> Result<()>
where
  R: CommandRunner,
  E: SysEnv,
  S: AsyncRead + AsyncWrite + Unpin + Send,
{
  let config = load_instance_config(instance, paths)?;
  let engine = ControlEngine::new(config, BorrowedRunner(runner), BorrowedEnv(env));
  server::handle_stream(stream, PeerInfo::default(), &engine).await
}

/// Thin reference adapter for [`CommandRunner`].
struct BorrowedRunner<'a, R>(&'a R);

impl<R: CommandRunner> CommandRunner for BorrowedRunner<'_, R> {
  fn run(&self, spec: &CommandSpec) -> impl Future<Output = Result<CommandOutput>> + Send {
    self.0.run(spec)
  }
}

/// Thin reference adapter for [`SysEnv`].
struct BorrowedEnv<'a, E>(&'a E);

impl<E: SysEnv> SysEnv for BorrowedEnv<'_, E> {
  fn effective_uid(&self) -> impl Future<Output = Result<u32>> + Send {
    self.0.effective_uid()
  }

  fn os_release(&self) -> impl Future<Output = Result<OsRelease>> + Send {
    self.0.os_release()
  }

  fn now_unix(&self) -> u64 {
    self.0.now_unix()
  }
}

/// Dispatches root-only host administration subcommands.
///
/// # Errors
///
/// Returns an error if configuration loading or the administration command fails.
async fn run_admin_command<R: CommandRunner, E: SysEnv, F: ReleaseFetcher>(
  cli: &Cli,
  paths: &HostPaths,
  runner: &R,
  env: &E,
  fetcher: &F,
) -> Result<()> {
  crate::admin::ensure_root(env).await?;
  match &cli.command {
    Command::Setup(args) => {
      let name = parse_instance(&args.name)?;
      let stacks = args.stacks.iter().copied().map(Into::into).collect();
      let config = setup::run_setup(runner, env, paths, &name, args.uid, stacks).await?;
      println!(
        "Provisioned {} (socket {}).",
        config.name,
        config.socket_path.display()
      );
    }
    Command::Teardown(args) => {
      let config = load_instance_config(&args.name, paths)?;
      let confirmation = match &args.yes {
        Some(val) => val.clone(),
        None => prompt_teardown_confirmation(&config.name)?,
      };
      teardown::run_teardown(runner, env, paths, &config, &confirmation).await?;
      println!("Removed instance {}.", config.name);
    }
    Command::Stack { action } => run_stack_command(cli, paths, runner, action).await?,
    Command::Access { action } => run_access_command(cli, paths, runner, action).await?,
    Command::Inspect => run_inspect_command(cli, paths, runner).await?,
    Command::Backup(args) => run_backup_cmd(cli, paths, runner, args).await?,
    Command::Restore(args) => {
      let config = load_instance_config(&cli.instance, paths)?;
      backup::run_restore_pqc(
        runner,
        &config,
        &args.backup_dir,
        args.start,
        PqcRestoreKeys {
          config_dir: &paths.config_dir,
          kem_key: args.pqc_key.as_deref(),
          signer_key: args.pqc_signer.as_deref(),
        },
      )
      .await?;
      println!("Restored backup from {}.", args.backup_dir.display());
    }
    Command::ImportData(args) => {
      let config = load_instance_config(&cli.instance, paths)?;
      import::run_import_data(runner, env, &config, &args.source_dir).await?;
      println!("Imported data from {}.", args.source_dir.display());
    }
    Command::SelfUpdate(args) => {
      let arch = update::current_release_arch()?;
      let trust_store = pqc::load_release_trust_store(args.pqc_trust_store.as_deref())?;
      let legacy_unsigned = if args.allow_legacy_unsigned {
        LegacyUnsignedPolicy::Allow
      } else {
        LegacyUnsignedPolicy::Reject
      };
      let policy = PqcUpdatePolicy {
        trust_store,
        legacy_unsigned,
      };
      let request = UpdateRequest {
        version: args.version.as_deref(),
        arch,
        policy: &policy,
      };
      let sha256 =
        update::run_self_update_with_policy(runner, env, fetcher, paths, &request).await?;
      println!("Updated botge-control (sha256: {sha256}).");
    }
    Command::RefreshUnits => {
      update::refresh_all_instance_units(runner, paths).await?;
    }
    Command::Pqc { action } => {
      let admin_action = match action {
        PqcCommand::Keygen => PqcAdminAction::Keygen,
        PqcCommand::KeyInspect => PqcAdminAction::KeyInspect,
        PqcCommand::AuditInit => PqcAdminAction::AuditInit,
        PqcCommand::AuditVerify => PqcAdminAction::AuditVerify,
        PqcCommand::KeygenRelease { .. } | PqcCommand::SignRelease { .. } => return Ok(()),
      };
      run_pqc_admin_command(cli, paths, runner, env, admin_action).await?;
    }
    _ => anyhow::bail!("Internal error: non-admin command routed to admin handler."),
  }
  Ok(())
}

/// Executes `backup` (legacy plaintext or `--pqc` hybrid encrypted).
///
/// # Errors
///
/// Returns an error if config loading or the backup operation fails.
async fn run_backup_cmd<R: CommandRunner>(
  cli: &Cli,
  paths: &HostPaths,
  runner: &R,
  args: &crate::cli::BackupArgs,
) -> Result<()> {
  let config = load_instance_config(&cli.instance, paths)?;
  if args.pqc {
    backup::run_backup_pqc(
      runner,
      &config,
      &args.dest_dir,
      &paths.config_dir,
      args.pqc_recipient.as_deref(),
    )
    .await?;
    println!("Verified PQC-encrypted backup: {}", args.dest_dir.display());
  } else {
    backup::run_backup(runner, &config, &args.dest_dir).await?;
    println!("Verified offline backup: {}", args.dest_dir.display());
  }
  Ok(())
}

/// Executes `pqc keygen-release`.
///
/// # Errors
///
/// Returns an error if key generation or writing output files fails.
fn run_keygen_release_cmd(public_out: &Path, seed_out: Option<&Path>) -> Result<()> {
  let (key_id, fp) = pqc::run_keygen_release(public_out, seed_out)?;
  println!("Generated release signing key {key_id} ({fp}).");
  Ok(())
}

/// Executes `pqc sign-release` using `seed_hex`.
///
/// # Errors
///
/// Returns an error if `seed_hex` is missing/invalid, reading `sums` fails, or writing fails.
fn run_sign_release_cmd(sums: &Path, out: &Path, seed_hex: Option<&str>) -> Result<()> {
  let seed = seed_hex.with_context(|| {
    format!(
      "Missing environment variable {}.",
      pqc::RELEASE_SIGNING_KEY_ENV
    )
  })?;
  let key_id = pqc::run_sign_release(sums, out, seed)?;
  println!("Signed {} with key {key_id}.", sums.display());
  Ok(())
}

/// Root-only post-quantum administration actions routed through [`run_pqc_admin_command`].
#[derive(Debug, Clone, Copy)]
enum PqcAdminAction {
  /// Generate instance hybrid KEM, backup signing, and audit signing keys.
  Keygen,
  /// Print public-key fingerprints.
  KeyInspect,
  /// Initialize `<app_dir>/state.chain.json`.
  AuditInit,
  /// Verify `<app_dir>/state.chain.json`.
  AuditVerify,
}

/// Executes root-only post-quantum administration commands with shared config loading.
///
/// # Errors
///
/// Returns an error if loading instance config or running the requested action fails.
async fn run_pqc_admin_command<R: CommandRunner, E: SysEnv>(
  cli: &Cli,
  paths: &HostPaths,
  runner: &R,
  env: &E,
  action: PqcAdminAction,
) -> Result<()> {
  let config = load_instance_config(&cli.instance, paths)?;
  match action {
    PqcAdminAction::Keygen => {
      let (kem_fp, sig_fp, audit_fp) = pqc::run_keygen(runner, &paths.config_dir, &config).await?;
      println!("Generated PQC keys (kem: {kem_fp}, sig: {sig_fp}, audit: {audit_fp}).");
    }
    PqcAdminAction::KeyInspect => {
      println!("{}", pqc::run_key_inspect(&paths.config_dir, &config)?);
    }
    PqcAdminAction::AuditInit => {
      let count = pqc::run_audit_init(runner, &config, env.now_unix()).await?;
      println!("Initialized state.chain.json ({count} entry).");
    }
    PqcAdminAction::AuditVerify => {
      let count = pqc::run_audit_verify(&paths.config_dir, &config)?;
      println!("Verified state.chain.json ({count} entries).");
    }
  }
  Ok(())
}

/// Executes `stack` subcommands.
///
/// # Errors
///
/// Returns an error if loading, updating, syncing stack configuration, or setting ownership fails.
async fn run_stack_command<R: CommandRunner>(
  cli: &Cli,
  paths: &HostPaths,
  runner: &R,
  action: &StackCommand,
) -> Result<()> {
  let name = parse_instance(&cli.instance)?;
  let cfg_path = config_path_for(&paths.config_dir, &name);
  match action {
    StackCommand::Enable { stack: s } => {
      let _guard = lock_instance(runner, &cfg_path).await?;
      let cfg = stack::enable_stack(&cfg_path, (*s).into())?;
      setup::set_app_ownership(runner, &cfg).await?;
      println!("Enabled stack; active stacks: {:?}", cfg.stacks);
    }
    StackCommand::Disable { stack: s } => {
      let _guard = lock_instance(runner, &cfg_path).await?;
      let cfg = stack::disable_stack(runner, &cfg_path, (*s).into()).await?;
      setup::set_app_ownership(runner, &cfg).await?;
      println!("Disabled stack; active stacks: {:?}", cfg.stacks);
    }
    StackCommand::Sync => {
      let cfg = InstanceConfig::load(&cfg_path)?;
      let written = stack::sync_stack_files(&cfg)?;
      setup::set_app_ownership(runner, &cfg).await?;
      println!("Synchronized {} file(s).", written.len());
    }
    StackCommand::List => {
      let cfg = InstanceConfig::load(&cfg_path)?;
      for item in cfg.stacks {
        println!("{item}");
      }
    }
  }
  Ok(())
}

/// Executes `access` subcommands.
///
/// # Errors
///
/// Returns an error if loading config or running group membership commands fails.
async fn run_access_command<R: CommandRunner>(
  cli: &Cli,
  paths: &HostPaths,
  runner: &R,
  action: &AccessCommand,
) -> Result<()> {
  let config = load_instance_config(&cli.instance, paths)?;
  match action {
    AccessCommand::Grant { username } => {
      access::grant_access(runner, &config, username).await?;
      println!("Granted access to {}.", config.group);
    }
    AccessCommand::Revoke { username } => {
      access::revoke_access(runner, &config, username).await?;
      println!("Revoked access from {}.", config.group);
    }
    AccessCommand::List => {
      for member in access::list_access(runner, &config).await? {
        println!("{member}");
      }
    }
  }
  Ok(())
}

/// Executes `inspect` diagnostics.
///
/// # Errors
///
/// Returns an error if loading config fails or any diagnostic check fails.
async fn run_inspect_command<R: CommandRunner>(
  cli: &Cli,
  paths: &HostPaths,
  runner: &R,
) -> Result<()> {
  let config = load_instance_config(&cli.instance, paths)?;
  let checks = inspect::run_inspect_with_pqc(runner, &config, Some(&paths.config_dir)).await;
  let mut any_failed = false;
  for check in checks {
    let mark = if check.ok { "OK" } else { "FAIL" };
    println!("[{mark}] {}\n{}", check.label, check.output.trim_end());
    if !check.ok {
      any_failed = true;
    }
  }
  ensure!(!any_failed, "One or more inspect checks failed.");
  Ok(())
}

/// Resolves the target Unix control socket path from `--socket`, `BOTGE_CONTROL_SOCKET`, or `--instance`.
///
/// # Errors
///
/// Returns an error if `--instance` is invalid.
pub fn resolve_socket_path(cli: &Cli) -> Result<PathBuf> {
  let env_socket = std::env::var_os("BOTGE_CONTROL_SOCKET");
  resolve_socket_path_with(cli, env_socket.as_deref())
}

/// Resolves the target Unix control socket path using an explicit `env_socket` override.
///
/// # Errors
///
/// Returns an error if `--instance` is invalid.
fn resolve_socket_path_with(cli: &Cli, env_socket: Option<&OsStr>) -> Result<PathBuf> {
  if let Some(path) = &cli.socket
    && !path.as_os_str().is_empty()
  {
    return Ok(path.clone());
  }
  if let Some(raw) = env_socket
    && !raw.is_empty()
  {
    return Ok(PathBuf::from(raw));
  }
  let name = parse_instance(&cli.instance)?;
  Ok(PathBuf::from("/run/botge-control").join(format!("{name}.sock")))
}

/// Builds the wire [`Operation`] for a socket client command.
///
/// # Errors
///
/// Returns an error if a digest argument is invalid or a non-socket command is passed.
pub fn build_socket_operation(command: &Command) -> Result<Operation> {
  match command {
    Command::Up => Ok(Operation::Up),
    Command::Stop => Ok(Operation::Stop),
    Command::Deploy(args) => Ok(Operation::Deploy {
      service: args.service.into(),
      digest: parse_optional_digest(args.digest.as_deref())?,
    }),
    Command::Rollback(args) => Ok(Operation::Rollback {
      service: args.service.into(),
      digest: parse_optional_digest(args.to.as_deref())?,
    }),
    Command::Status => Ok(Operation::Status),
    Command::Logs(args) => Ok(Operation::Logs {
      service: args.service.into(),
      lines: args.lines,
    }),
    Command::Prune => Ok(Operation::Prune),
    _ => anyhow::bail!("Internal error: non-socket command routed to socket client."),
  }
}

/// Formats one streamed [`ServerMessage`] for stdout/stderr display.
#[must_use]
pub fn format_server_message(
  msg: &ServerMessage,
  json_mode: bool,
) -> (Option<String>, Option<String>) {
  if json_mode {
    return (serde_json::to_string(msg).ok(), None);
  }
  match msg {
    ServerMessage::Log { line, .. } => (Some(line.clone()), None),
    ServerMessage::Event { stage, message, .. } => (None, Some(format!("[{stage}] {message}"))),
    ServerMessage::Result {
      status,
      message,
      data,
      ..
    } => {
      let stdout = data
        .as_ref()
        .filter(|_| matches!(status, ResultStatus::Ok))
        .and_then(|payload| serde_json::to_string_pretty(payload).ok());
      (stdout, Some(message.clone()))
    }
  }
}

/// Sends a socket command to the configured Unix control socket and streams output.
///
/// # Errors
///
/// Returns an error if the request fails, times out, or returns a non-`ok` status.
#[cfg_attr(coverage_nightly, coverage(off))]
async fn run_socket_command(cli: &Cli) -> Result<()> {
  let socket_path = resolve_socket_path(cli)?;
  let op = build_socket_operation(&cli.command)?;
  let req = Request {
    v: PROTOCOL_VERSION,
    op,
  };
  let json_mode = cli.json;
  let result = client::send_request(&socket_path, &req, CLIENT_TIMEOUT, |msg| {
    print_server_message(msg, json_mode);
  })
  .await?;
  handle_terminal_result(result)
}

/// Executes a socket command over an already-connected stream.
///
/// # Errors
///
/// Returns an error if framing fails or the server returns a non-`ok` status.
pub async fn run_socket_on_stream<S>(stream: S, cli: &Cli) -> Result<()>
where
  S: AsyncRead + AsyncWrite + Unpin + Send,
{
  let op = build_socket_operation(&cli.command)?;
  let req = Request {
    v: PROTOCOL_VERSION,
    op,
  };
  let json_mode = cli.json;
  let result = client::send_request_stream(stream, &req, CLIENT_TIMEOUT, |msg| {
    print_server_message(msg, json_mode);
  })
  .await?;
  handle_terminal_result(result)
}

/// Prints one streamed [`ServerMessage`] to stdout/stderr.
fn print_server_message(msg: &ServerMessage, json_mode: bool) {
  let (out, err) = format_server_message(msg, json_mode);
  if let Some(line) = out {
    println!("{line}");
  }
  if let Some(line) = err {
    eprintln!("{line}");
  }
}

/// Maps the terminal [`ServerMessage::Result`] to `Ok(())` or an error.
///
/// # Errors
///
/// Returns an error if the status is not [`ResultStatus::Ok`].
fn handle_terminal_result(result: ServerMessage) -> Result<()> {
  match result {
    ServerMessage::Result {
      status: ResultStatus::Ok,
      ..
    } => Ok(()),
    ServerMessage::Result { message, .. } => anyhow::bail!("{message}"),
    _ => anyhow::bail!("Unexpected non-terminal response from control socket."),
  }
}

/// Prompts the operator to type `DELETE` before tearing down an instance.
///
/// # Errors
///
/// Returns an error if reading from standard input fails.
#[cfg_attr(coverage_nightly, coverage(off))]
fn prompt_teardown_confirmation(name: &InstanceName) -> Result<String> {
  prompt_teardown_confirmation_from(name, &mut io::stdin().lock())
}

/// Reads teardown confirmation from `reader`.
///
/// # Errors
///
/// Returns an error if reading from `reader` fails.
fn prompt_teardown_confirmation_from(
  name: &InstanceName,
  reader: &mut impl BufRead,
) -> Result<String> {
  eprintln!(
    "WARNING: This will permanently remove instance '{name}', its rootless Docker volumes, and secrets."
  );
  eprint!("Type DELETE to continue: ");
  let mut line = String::new();
  reader.read_line(&mut line)?;
  Ok(line.trim().to_owned())
}

#[cfg(test)]
#[path = "app_tests.rs"]
mod tests;
