//! Deploys and rollbacks: verifying an image, starting it, and rolling back when it fails.

use anyhow::{Context as _, Result, ensure};
use serde_json::{Value, json};
use tokio::io::AsyncWrite;

use super::{ControlEngine, PeerInfo, emit_event};
use crate::{
  DeployService, ImageDigest, ImageRef,
  protocol::{ResultStatus, ServerMessage},
  runner::{CommandRunner, SysEnv},
  state::{ControlState, HistoryEntry},
};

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

impl<R: CommandRunner, E: SysEnv> ControlEngine<R, E> {
  /// Handles `deploy <service> [digest]`.
  pub(super) async fn exec_deploy<W: AsyncWrite + Unpin + Send>(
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

    if matches!(
      service,
      DeployService::Quantum
        | DeployService::Chemistry
        | DeployService::Analysis
        | DeployService::Robotics
        | DeployService::Orbital
    ) {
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
  pub(super) async fn exec_rollback<W: AsyncWrite + Unpin + Send>(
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
    if let Err(err) = self.persist_deploy_state(state, service, kind) {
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

  /// Prepares the signed audit entry (when enabled) before atomically persisting `state.json`
  /// and then writing the updated `state.chain.json`.
  ///
  /// # Errors
  ///
  /// Returns an error if serialization, audit signing, or atomic file persistence fails.
  fn persist_deploy_state(
    &self,
    state: &ControlState,
    service: DeployService,
    kind: DeployKind,
  ) -> Result<()> {
    let encoded_state = state.to_json_bytes()?;
    let audit_action = match kind {
      DeployKind::Deploy(_) => format!("deploy:{service}"),
      DeployKind::Rollback => format!("rollback:{service}"),
    };
    let prepared_audit = crate::admin::pqc::prepare_state_audit_if_enabled(
      &self.config.app_dir,
      &audit_action,
      &encoded_state,
      self.env.now_unix(),
    )?;
    ControlState::save_encoded_atomic(&self.state_path(), &encoded_state)?;
    if let Some(chain) = prepared_audit {
      crate::admin::pqc::write_state_audit(&self.config.app_dir, &chain)?;
    }
    Ok(())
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
