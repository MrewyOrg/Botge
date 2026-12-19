//! Docker Compose orchestration, digest verification, auto-rollback, and pruning.

use std::{collections::BTreeMap, path::PathBuf};

use anyhow::Result;
use serde_json::Value;
use tokio::io::AsyncWrite;

use crate::{
  DeployService,
  config::InstanceConfig,
  protocol::{Operation, PROTOCOL_VERSION, ResultStatus, ServerMessage, StreamKind, write_message},
  runner::{CommandOutput, CommandRunner, CommandSpec, SysEnv},
  state::ControlState,
};

mod deploy;
mod maintenance;

/// Authenticated peer identity extracted from `SO_PEERCRED`.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct PeerInfo {
  /// Effective UID of the connecting client process.
  pub uid: Option<u32>,
  /// Process ID of the connecting client process.
  pub pid: Option<i32>,
}

/// Core Compose control engine parameterized over mockable runner and environment traits.
#[derive(Debug)]
pub struct ControlEngine<R, E> {
  /// Instance configuration.
  config: InstanceConfig,
  /// Subprocess runner.
  runner: R,
  /// Host environment reader.
  env: E,
}

impl<R: CommandRunner, E: SysEnv> ControlEngine<R, E> {
  /// Creates a new [`ControlEngine`] for `config`.
  #[must_use]
  pub const fn new(config: InstanceConfig, runner: R, env: E) -> Self {
    Self {
      config,
      runner,
      env,
    }
  }

  /// Returns the instance configuration.
  #[must_use]
  pub const fn config(&self) -> &InstanceConfig {
    &self.config
  }

  /// Returns the path to `state.json` inside `app_dir`.
  #[must_use]
  pub fn state_path(&self) -> PathBuf {
    self.config.app_dir.join("state.json")
  }

  /// Executes one validated [`Operation`], streaming events/logs to `writer`.
  pub async fn execute<W: AsyncWrite + Unpin + Send>(
    &self,
    op: &Operation,
    peer: PeerInfo,
    writer: &mut W,
  ) -> ServerMessage {
    match op {
      Operation::Up => self.exec_up(writer).await,
      Operation::Stop => self.exec_stop(writer).await,
      Operation::Deploy { service, digest } => {
        self
          .exec_deploy(*service, digest.as_ref(), peer, writer)
          .await
      }
      Operation::Rollback { service, digest } => {
        self.exec_rollback(*service, digest.as_ref(), writer).await
      }
      Operation::Status => self.exec_status().await,
      Operation::Logs { service, lines } => self.exec_logs(*service, *lines, writer).await,
      Operation::Prune => self.exec_prune(writer).await,
    }
  }

  /// Runs `docker compose up -d --wait --wait-timeout <timeout>`.
  async fn exec_up<W: AsyncWrite + Unpin + Send>(&self, writer: &mut W) -> ServerMessage {
    let state = match ControlState::load(&self.state_path()) {
      Ok(state) => state,
      Err(err) => return ServerMessage::result(ResultStatus::Error, err.to_string(), None),
    };
    emit_event(writer, "up", "Starting Compose stack.").await;
    let timeout = self.config.wait_timeout_secs.to_string();
    let spec = self.compose_command(
      &state,
      None,
      ["up", "-d", "--wait", "--wait-timeout", &timeout],
    );
    match self.run_and_stream(&spec, writer).await {
      Ok(output) if output.is_success() => {
        ServerMessage::result(ResultStatus::Ok, "Compose stack is up.", None)
      }
      Ok(output) => ServerMessage::result(
        ResultStatus::Error,
        format!(
          "docker compose up exited with status {}.",
          output.status_code
        ),
        None,
      ),
      Err(err) => ServerMessage::result(ResultStatus::Error, err.to_string(), None),
    }
  }

  /// Runs `docker compose stop`.
  async fn exec_stop<W: AsyncWrite + Unpin + Send>(&self, writer: &mut W) -> ServerMessage {
    let state = match ControlState::load(&self.state_path()) {
      Ok(state) => state,
      Err(err) => return ServerMessage::result(ResultStatus::Error, err.to_string(), None),
    };
    emit_event(writer, "stop", "Stopping Compose stack.").await;
    let spec = self.compose_command(&state, None, ["stop"]);
    match self.run_and_stream(&spec, writer).await {
      Ok(output) if output.is_success() => {
        ServerMessage::result(ResultStatus::Ok, "Compose stack stopped.", None)
      }
      Ok(output) => ServerMessage::result(
        ResultStatus::Error,
        format!(
          "docker compose stop exited with status {}.",
          output.status_code
        ),
        None,
      ),
      Err(err) => ServerMessage::result(ResultStatus::Error, err.to_string(), None),
    }
  }

  /// Builds a `docker compose` [`CommandSpec`] with overlay `-f` flags and pinned env.
  fn compose_command<I, S>(
    &self,
    state: &ControlState,
    override_image: Option<(DeployService, &str)>,
    sub_args: I,
  ) -> CommandSpec
  where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
  {
    let mut args = vec!["compose".to_owned()];
    for file in compose_files(&self.config) {
      args.push("-f".to_owned());
      args.push(file.display().to_string());
    }
    for arg in sub_args {
      args.push(arg.as_ref().to_owned());
    }
    let mut spec = CommandSpec::new("docker")
      .args(args)
      .cwd(&self.config.app_dir);
    spec.env = compose_env(&self.config, state, override_image);
    spec
  }

  /// Builds a plain `docker` [`CommandSpec`] with rootless env.
  fn docker_command<I, S>(
    &self,
    state: &ControlState,
    override_image: Option<(DeployService, &str)>,
    args: I,
  ) -> CommandSpec
  where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
  {
    let mut spec = CommandSpec::new("docker")
      .args(args.into_iter().map(|arg| arg.as_ref().to_owned()))
      .cwd(&self.config.app_dir);
    spec.env = compose_env(&self.config, state, override_image);
    spec
  }

  /// Runs `spec` and forwards captured stdout/stderr lines as [`ServerMessage::Log`].
  ///
  /// # Errors
  ///
  /// Returns an error if spawning or running `spec` fails.
  async fn run_and_stream<W: AsyncWrite + Unpin + Send>(
    &self,
    spec: &CommandSpec,
    writer: &mut W,
  ) -> Result<CommandOutput> {
    let output = self.runner.run(spec).await?;
    for line in output.stdout.lines() {
      let _write_res = write_message(
        writer,
        &ServerMessage::Log {
          v: PROTOCOL_VERSION,
          stream: StreamKind::Stdout,
          line: line.to_owned(),
        },
      )
      .await;
    }
    for line in output.stderr.lines() {
      let _write_res = write_message(
        writer,
        &ServerMessage::Log {
          v: PROTOCOL_VERSION,
          stream: StreamKind::Stderr,
          line: line.to_owned(),
        },
      )
      .await;
    }
    Ok(output)
  }
}

/// Emits one [`ServerMessage::Event`] to `writer`, ignoring broken-pipe errors.
async fn emit_event<W: AsyncWrite + Unpin + Send>(writer: &mut W, stage: &str, message: &str) {
  let _write_res = write_message(
    writer,
    &ServerMessage::Event {
      v: PROTOCOL_VERSION,
      stage: stage.to_owned(),
      message: message.to_owned(),
    },
  )
  .await;
}

/// Computes the ordered list of Compose `-f` files for `config`.
#[must_use]
pub fn compose_files(config: &InstanceConfig) -> Vec<PathBuf> {
  let mut files = vec![config.app_dir.join("compose.yaml")];
  for stack in &config.stacks {
    files.push(config.app_dir.join(stack.compose_file()));
  }
  let override_file = config.app_dir.join("compose.override.yaml");
  if override_file.is_file() {
    files.push(override_file);
  }
  files
}

/// Builds the environment map for rootless `docker` / `docker compose` invocations.
#[must_use]
pub fn compose_env(
  config: &InstanceConfig,
  state: &ControlState,
  override_image: Option<(DeployService, &str)>,
) -> BTreeMap<String, String> {
  let mut env = BTreeMap::new();
  env.insert(
    "XDG_RUNTIME_DIR".to_owned(),
    config.runtime_dir.display().to_string(),
  );
  env.insert(
    "DOCKER_HOST".to_owned(),
    format!("unix://{}/docker.sock", config.runtime_dir.display()),
  );
  for service in [
    DeployService::Botge,
    DeployService::Quantum,
    DeployService::Chemistry,
    DeployService::Analysis,
    DeployService::Robotics,
    DeployService::Orbital,
  ] {
    if let Some(pinned) = state.current(service) {
      env.insert(service.env_var().to_owned(), pinned.as_str().to_owned());
    }
  }
  if let Some((service, image)) = override_image {
    env.insert(service.env_var().to_owned(), image.to_owned());
  }
  env
}

/// Parses `docker compose ps -a --format json` output (JSON array or NDJSON lines).
#[must_use]
pub fn parse_ps_containers(raw: &str) -> Vec<Value> {
  let trimmed = raw.trim();
  if trimmed.is_empty() {
    return Vec::new();
  }
  if let Ok(Value::Array(items)) = serde_json::from_str::<Value>(trimmed) {
    return items;
  }
  trimmed
    .lines()
    .filter_map(|line| serde_json::from_str::<Value>(line.trim()).ok())
    .collect()
}

#[cfg(test)]
#[path = "compose_tests.rs"]
pub(crate) mod tests;
