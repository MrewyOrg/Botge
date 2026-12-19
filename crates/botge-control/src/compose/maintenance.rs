//! Status, logs and pruning of the running Compose project.

use std::collections::BTreeSet;

use anyhow::{Result, ensure};
use serde_json::json;
use tokio::io::AsyncWrite;

use super::{ControlEngine, emit_event, parse_ps_containers};
use crate::{
  DeployService, LogService,
  protocol::{DEFAULT_LOG_LINES, ResultStatus, ServerMessage},
  runner::{CommandRunner, SysEnv},
  state::ControlState,
};

impl<R: CommandRunner, E: SysEnv> ControlEngine<R, E> {
  /// Queries Compose container status and returns pinned state alongside container info.
  pub(super) async fn exec_status(&self) -> ServerMessage {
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
  pub(super) async fn exec_logs<W: AsyncWrite + Unpin + Send>(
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
  pub(super) async fn exec_prune<W: AsyncWrite + Unpin + Send>(
    &self,
    writer: &mut W,
  ) -> ServerMessage {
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
      DeployService::Analysis,
      DeployService::Robotics,
      DeployService::Orbital,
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
}
