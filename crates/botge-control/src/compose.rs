//! Docker Compose orchestration, digest verification, auto-rollback, and pruning.

use std::{
  collections::{BTreeMap, BTreeSet},
  path::PathBuf,
};

use anyhow::{Context as _, Result, ensure};
use serde_json::{Value, json};
use tokio::io::AsyncWrite;

use crate::{
  DeployService, ImageDigest, ImageRef, LogService,
  config::InstanceConfig,
  protocol::{
    DEFAULT_LOG_LINES, Operation, PROTOCOL_VERSION, ResultStatus, ServerMessage, StreamKind,
    write_message,
  },
  runner::{CommandOutput, CommandRunner, CommandSpec, SysEnv},
  state::{ControlState, HistoryEntry},
};

/// Authenticated peer identity extracted from `SO_PEERCRED`.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct PeerInfo {
  /// Effective UID of the connecting client process.
  pub uid: Option<u32>,
  /// Process ID of the connecting client process.
  pub pid: Option<i32>,
}

/// Whether a verified image becomes the newest history entry or only the current pin.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DeployKind {
  /// A deploy by `peer`: the image moves to the front of the rollback history.
  Deploy(PeerInfo),
  /// A rollback: the image is pinned but history keeps its order, so the next rollback steps
  /// further back.
  Rollback,
}

/// What an automatic rollback after a failed deploy achieved.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RollbackOutcome {
  /// The previous image is running and passed the deploy checks.
  Restored,
  /// No verified previous image was recorded.
  NothingToRestore,
  /// Restoring failed, so the service was stopped.
  Stopped,
  /// Restoring failed and stopping the service failed too.
  StopFailed,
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

  /// Handles `deploy <service> [digest]`.
  async fn exec_deploy<W: AsyncWrite + Unpin + Send>(
    &self,
    service: DeployService,
    digest: Option<&ImageDigest>,
    peer: PeerInfo,
    writer: &mut W,
  ) -> ServerMessage {
    let mut state = match ControlState::load(&self.state_path()) {
      Ok(state) => state,
      Err(err) => return ServerMessage::result(ResultStatus::Error, err.to_string(), None),
    };

    if matches!(service, DeployService::Quantum | DeployService::Chemistry) {
      match self.service_configured(&state, service).await {
        Ok(true) => {}
        Ok(false) => {
          let message = format!("{service} sidecar is not configured in Compose; skipping.");
          emit_event(writer, "skip", &message).await;
          return ServerMessage::result(
            ResultStatus::Ok,
            message,
            Some(json!({ "service": service, "skipped": true })),
          );
        }
        Err(err) => return ServerMessage::result(ResultStatus::Error, err.to_string(), None),
      }
    }

    let target = match resolve_deploy_target(&state, service, digest) {
      Ok(target) => target,
      Err(msg) => return ServerMessage::result(ResultStatus::Denied, msg, None),
    };

    self
      .deploy_target(
        service,
        &target,
        DeployKind::Deploy(peer),
        &mut state,
        writer,
      )
      .await
  }

  /// Handles `rollback <service> [--to digest]`.
  async fn exec_rollback<W: AsyncWrite + Unpin + Send>(
    &self,
    service: DeployService,
    digest: Option<&ImageDigest>,
    writer: &mut W,
  ) -> ServerMessage {
    let mut state = match ControlState::load(&self.state_path()) {
      Ok(state) => state,
      Err(err) => return ServerMessage::result(ResultStatus::Error, err.to_string(), None),
    };

    let target = match resolve_rollback_target(&state, service, digest) {
      Ok(target) => target,
      Err(msg) => return ServerMessage::result(ResultStatus::Denied, msg, None),
    };
    self
      .deploy_target(service, &target, DeployKind::Rollback, &mut state, writer)
      .await
  }

  /// Deploys `target`, verifies it, rolls back automatically on failure, and saves state.
  async fn deploy_target<W: AsyncWrite + Unpin + Send>(
    &self,
    service: DeployService,
    target: &ImageRef,
    kind: DeployKind,
    state: &mut ControlState,
    writer: &mut W,
  ) -> ServerMessage {
    // Redeploying the pinned image has no other image to fall back to.
    let previous = state
      .current(service)
      .filter(|current| *current != target)
      .cloned();
    if let Err(err) = self.verify_compose_image(state, service, target).await {
      return ServerMessage::result(ResultStatus::Error, err.to_string(), None);
    }

    emit_event(
      writer,
      "deploy",
      &format!("Deploying {service} ({target})."),
    )
    .await;
    let failure = self
      .start_and_verify(state, service, target, true, writer)
      .await
      .err();
    if let Some(err) = failure {
      emit_event(writer, "deploy_failed", &format!("{err:#}")).await;
      let message = match self
        .auto_rollback(service, previous.as_ref(), state, writer)
        .await
      {
        RollbackOutcome::Restored | RollbackOutcome::NothingToRestore => {
          format!("Failed to deploy {service} ({target}): {err:#}")
        }
        RollbackOutcome::Stopped => format!(
          "Failed to deploy {service} ({target}) and to restore the previous image, so \
           {service} was stopped: {err:#}"
        ),
        RollbackOutcome::StopFailed => format!(
          "Failed to deploy {service} ({target}), to restore the previous image, and to stop \
           {service}: {err:#}"
        ),
      };
      return ServerMessage::result(ResultStatus::Error, message, None);
    }

    match kind {
      DeployKind::Deploy(peer) => state.record_deploy(
        service,
        HistoryEntry {
          image: target.clone(),
          deployed_at_unix: self.env.now_unix(),
          peer_uid: peer.uid,
          peer_pid: peer.pid,
        },
        self.config.rollback_retention,
      ),
      DeployKind::Rollback => state.set_current(service, target.clone()),
    }
    if let Err(err) = state.save_atomic(&self.state_path()) {
      return ServerMessage::result(ResultStatus::Error, err.to_string(), None);
    }

    let verb = match kind {
      DeployKind::Deploy(_) => "Deployed",
      DeployKind::Rollback => "Rolled back",
    };
    ServerMessage::result(
      ResultStatus::Ok,
      format!("{verb} {service} ({target})."),
      Some(json!({ "service": service, "image": target })),
    )
  }

  /// Starts `service` on `image` with `up --wait`, then checks the running image and health.
  ///
  /// # Errors
  ///
  /// Returns an error if Compose fails, the container is unhealthy, or it runs another image.
  async fn start_and_verify<W: AsyncWrite + Unpin + Send>(
    &self,
    state: &ControlState,
    service: DeployService,
    image: &ImageRef,
    pull: bool,
    writer: &mut W,
  ) -> Result<()> {
    let timeout = self.config.wait_timeout_secs.to_string();
    let mut args = vec!["up", "-d", "--no-deps"];
    if pull {
      args.extend(["--pull", "always"]);
    }
    args.extend([
      "--wait",
      "--wait-timeout",
      &timeout,
      service.compose_service(),
    ]);
    let spec = self.compose_command(state, Some((service, image.as_str())), args);
    let output = self.run_and_stream(&spec, writer).await?;
    ensure!(
      output.is_success(),
      "docker compose up exited with status {}.",
      output.status_code
    );
    self.verify_running_container(state, service, image).await
  }

  /// Restores the last verified image with the same checks as a deploy, and stops `service`
  /// when that also fails.
  async fn auto_rollback<W: AsyncWrite + Unpin + Send>(
    &self,
    service: DeployService,
    previous: Option<&ImageRef>,
    state: &ControlState,
    writer: &mut W,
  ) -> RollbackOutcome {
    let Some(prev_ref) = previous else {
      emit_event(
        writer,
        "rollback",
        &format!("No other verified image to restore for {service}."),
      )
      .await;
      return RollbackOutcome::NothingToRestore;
    };
    emit_event(
      writer,
      "rollback",
      &format!("Restoring previous image {prev_ref} for {service}."),
    )
    .await;
    let restored = match self.verify_compose_image(state, service, prev_ref).await {
      Ok(()) => {
        self
          .start_and_verify(state, service, prev_ref, false, writer)
          .await
      }
      Err(err) => Err(err),
    };
    let err = match restored {
      Ok(()) => {
        emit_event(writer, "rollback", &format!("Restored {prev_ref}.")).await;
        return RollbackOutcome::Restored;
      }
      Err(err) => err,
    };
    emit_event(
      writer,
      "rollback_failed",
      &format!("Could not restore {prev_ref}: {err:#}"),
    )
    .await;
    let stop_spec = self.compose_command(state, None, ["stop", service.compose_service()]);
    match self.run_and_stream(&stop_spec, writer).await {
      Ok(out) if out.is_success() => {
        emit_event(writer, "stopped", &format!("Stopped {service}.")).await;
        RollbackOutcome::Stopped
      }
      Ok(out) => {
        emit_event(
          writer,
          "stop_failed",
          &format!("Could not stop {service} (exit {}).", out.status_code),
        )
        .await;
        RollbackOutcome::StopFailed
      }
      Err(err) => {
        emit_event(
          writer,
          "stop_failed",
          &format!("Could not stop {service}: {err}"),
        )
        .await;
        RollbackOutcome::StopFailed
      }
    }
  }

  /// Checks whether `service` is present in the resolved Compose configuration.
  ///
  /// # Errors
  ///
  /// Returns an error if `docker compose config --services` fails.
  async fn service_configured(&self, state: &ControlState, service: DeployService) -> Result<bool> {
    let spec = self.compose_command(state, None, ["config", "--services"]);
    let output = self.runner.run(&spec).await?;
    ensure!(
      output.is_success(),
      "docker compose config --services failed: {}",
      output.stderr.trim()
    );
    Ok(
      output
        .stdout
        .lines()
        .any(|line| line.trim() == service.compose_service()),
    )
  }

  /// Ensures Compose resolves `service` to `expected_image` via its image env var.
  ///
  /// # Errors
  ///
  /// Returns an error if `docker compose config --format json` fails or resolves a different image.
  async fn verify_compose_image(
    &self,
    state: &ControlState,
    service: DeployService,
    expected: &ImageRef,
  ) -> Result<()> {
    let expected_image = expected.as_str();
    let spec = self.compose_command(
      state,
      Some((service, expected_image)),
      ["config", "--format", "json"],
    );
    let output = self.runner.run(&spec).await?;
    ensure!(
      output.is_success(),
      "docker compose config --format json failed: {}",
      output.stderr.trim()
    );
    let parsed: Value =
      serde_json::from_str(&output.stdout).context("Invalid JSON from docker compose config.")?;
    let configured = parsed
      .get("services")
      .and_then(|services| services.get(service.compose_service()))
      .and_then(|svc| svc.get("image"))
      .and_then(Value::as_str)
      .unwrap_or_default();
    ensure!(
      configured == expected_image,
      "Compose must use {} for the {service} image (resolved '{configured}').",
      service.env_var()
    );
    Ok(())
  }

  /// Inspects the running container and verifies its image and health status.
  ///
  /// # Errors
  ///
  /// Returns an error if the container is missing, `docker inspect` fails, or image/health mismatches.
  async fn verify_running_container(
    &self,
    state: &ControlState,
    service: DeployService,
    expected_ref: &ImageRef,
  ) -> Result<()> {
    let ps_spec = self.compose_command(
      state,
      Some((service, expected_ref.as_str())),
      ["ps", "-q", service.compose_service()],
    );
    let ps_out = self.runner.run(&ps_spec).await?;
    ensure!(ps_out.is_success(), "docker compose ps -q failed.");
    let container = ps_out.stdout.trim();
    ensure!(
      !container.is_empty(),
      "No running container found for {service}."
    );

    let inspect_spec = self.docker_command(
      state,
      None,
      [
        "inspect",
        "--format",
        "{{.Config.Image}}\n{{.State.Health.Status}}",
        container,
      ],
    );
    let inspect_out = self.runner.run(&inspect_spec).await?;
    ensure!(
      inspect_out.is_success(),
      "docker inspect failed: {}",
      inspect_out.stderr.trim()
    );
    let mut lines = inspect_out.stdout.lines();
    let running_image = lines.next().unwrap_or_default().trim();
    let health = lines.next().unwrap_or_default().trim();
    ensure!(
      running_image == expected_ref.as_str() && health == "healthy",
      "Running {service} image ({running_image}) or health ({health}) does not match {expected_ref}."
    );
    Ok(())
  }

  /// Queries Compose container status and returns pinned state alongside container info.
  async fn exec_status(&self) -> ServerMessage {
    let state = match ControlState::load(&self.state_path()) {
      Ok(state) => state,
      Err(err) => return ServerMessage::result(ResultStatus::Error, err.to_string(), None),
    };
    let spec = self.compose_command(&state, None, ["ps", "-a", "--format", "json"]);
    let output = match self.runner.run(&spec).await {
      Ok(output) => output,
      Err(err) => return ServerMessage::result(ResultStatus::Error, err.to_string(), None),
    };
    if !output.is_success() {
      return ServerMessage::result(
        ResultStatus::Error,
        format!("docker compose ps failed: {}", output.stderr.trim()),
        None,
      );
    }
    let containers = parse_ps_containers(&output.stdout);
    ServerMessage::result(
      ResultStatus::Ok,
      "Status retrieved.",
      Some(json!({
        "instance": self.config.name,
        "stacks": self.config.stacks,
        "services": state.services,
        "containers": containers,
      })),
    )
  }

  /// Streams bounded container logs for `service`.
  async fn exec_logs<W: AsyncWrite + Unpin + Send>(
    &self,
    service: LogService,
    lines: Option<u16>,
    writer: &mut W,
  ) -> ServerMessage {
    let state = match ControlState::load(&self.state_path()) {
      Ok(state) => state,
      Err(err) => return ServerMessage::result(ResultStatus::Error, err.to_string(), None),
    };
    let tail = lines.unwrap_or(DEFAULT_LOG_LINES).to_string();
    let spec = self.compose_command(
      &state,
      None,
      ["logs", "--no-color", "--tail", &tail, service.as_str()],
    );
    match self.run_and_stream(&spec, writer).await {
      Ok(output) if output.is_success() => {
        ServerMessage::result(ResultStatus::Ok, format!("Streamed {service} logs."), None)
      }
      Ok(output) => ServerMessage::result(
        ResultStatus::Error,
        format!(
          "docker compose logs exited with status {}.",
          output.status_code
        ),
        None,
      ),
      Err(err) => ServerMessage::result(ResultStatus::Error, err.to_string(), None),
    }
  }

  /// Prunes unreferenced Botge images while retaining running and history digests.
  async fn exec_prune<W: AsyncWrite + Unpin + Send>(&self, writer: &mut W) -> ServerMessage {
    let state = match ControlState::load(&self.state_path()) {
      Ok(state) => state,
      Err(err) => return ServerMessage::result(ResultStatus::Error, err.to_string(), None),
    };
    let mut protected: BTreeSet<String> = state
      .protected_images()
      .into_iter()
      .map(|img| img.as_str().to_owned())
      .collect();

    if let Err(err) = self.collect_running_images(&state, &mut protected).await {
      return ServerMessage::result(ResultStatus::Error, err.to_string(), None);
    }

    let mut removed = Vec::new();
    for service in [
      DeployService::Botge,
      DeployService::Quantum,
      DeployService::Chemistry,
    ] {
      let list_spec = self.docker_command(
        &state,
        None,
        [
          "images",
          "--no-trunc",
          "--digests",
          "--format",
          "{{.Repository}}@{{.Digest}} {{.ID}}",
          service.repository(),
        ],
      );
      let list_out = match self.runner.run(&list_spec).await {
        Ok(out) => out,
        Err(err) => return ServerMessage::result(ResultStatus::Error, err.to_string(), None),
      };
      if !list_out.is_success() {
        return ServerMessage::result(
          ResultStatus::Error,
          format!("docker images failed: {}", list_out.stderr.trim()),
          None,
        );
      }

      for line in list_out.stdout.lines() {
        let mut parts = line.split_whitespace();
        let Some(repo_digest) = parts.next() else {
          continue;
        };
        let Some(image_id) = parts.next() else {
          continue;
        };
        if protected.contains(repo_digest) || protected.contains(image_id) {
          continue;
        }
        emit_event(
          writer,
          "prune",
          &format!("Removing {repo_digest} ({image_id})."),
        )
        .await;
        let rmi_spec = self.docker_command(&state, None, ["rmi", image_id]);
        if let Ok(rmi_out) = self.runner.run(&rmi_spec).await
          && rmi_out.is_success()
        {
          removed.push(repo_digest.to_owned());
        }
      }
    }

    ServerMessage::result(
      ResultStatus::Ok,
      format!("Pruned {} unused image(s).", removed.len()),
      Some(json!({ "removed": removed, "retained_count": protected.len() })),
    )
  }

  /// Adds all currently running/stopped Compose container image IDs and state image IDs to `protected`.
  ///
  /// # Errors
  ///
  /// Returns an error if listing or inspecting Compose containers or images fails.
  async fn collect_running_images(
    &self,
    state: &ControlState,
    protected: &mut BTreeSet<String>,
  ) -> Result<()> {
    for image_ref in state.protected_images() {
      let img_spec = self.docker_command(
        state,
        None,
        [
          "image",
          "inspect",
          "--format",
          "{{.Id}}",
          image_ref.as_str(),
        ],
      );
      let img_out = self.runner.run(&img_spec).await?;
      if img_out.is_success() {
        let id = img_out.stdout.trim();
        if !id.is_empty() {
          protected.insert(id.to_owned());
        }
      }
    }
    let ps_spec = self.compose_command(state, None, ["ps", "-aq"]);
    let ps_out = self.runner.run(&ps_spec).await?;
    ensure!(ps_out.is_success(), "docker compose ps -aq failed.");
    for container in ps_out.stdout.split_whitespace() {
      let inspect_spec = self.docker_command(
        state,
        None,
        ["inspect", "--format", "{{.Image}}", container],
      );
      let inspect_out = self.runner.run(&inspect_spec).await?;
      if inspect_out.is_success() {
        let img = inspect_out.stdout.trim();
        if !img.is_empty() {
          protected.insert(img.to_owned());
        }
      }
    }
    Ok(())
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

/// Resolves the image for `deploy`: the explicit digest, or else the pinned one.
///
/// # Errors
///
/// Returns a denial message if no digest is given and none is pinned.
fn resolve_deploy_target(
  state: &ControlState,
  service: DeployService,
  digest: Option<&ImageDigest>,
) -> std::result::Result<ImageRef, String> {
  if let Some(explicit) = digest {
    return Ok(ImageRef::from_service_digest(service, explicit));
  }
  state.current(service).cloned().ok_or_else(|| {
    format!("No pinned digest recorded for {service}; deploy it with a sha256 digest.")
  })
}

/// Resolves the image for `rollback`: `--to` if it is in the history, or else the entry after
/// the current one, so repeated rollbacks step back through history.
///
/// # Errors
///
/// Returns a denial message if `--to` is outside the history or no older image is recorded.
fn resolve_rollback_target(
  state: &ControlState,
  service: DeployService,
  digest: Option<&ImageDigest>,
) -> std::result::Result<ImageRef, String> {
  if let Some(explicit) = digest {
    let target = ImageRef::from_service_digest(service, explicit);
    return if state.in_history(service, &target) {
      Ok(target)
    } else {
      Err(format!(
        "{target} is not in the {service} rollback history; deploy it with a digest instead."
      ))
    };
  }
  state
    .previous_digest(service)
    .cloned()
    .ok_or_else(|| format!("No older verified image recorded for {service}."))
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
