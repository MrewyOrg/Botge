//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use std::{
  assert_matches,
  collections::VecDeque,
  fs,
  path::Path,
  sync::{Arc, Mutex},
};

use anyhow::Result;
use serde_json::json;
use tempfile::tempdir;

use super::{ControlEngine, PeerInfo, compose_env, compose_files, parse_ps_containers};
use crate::{
  DeployService, ImageDigest, ImageRef, InstanceName, LogService, Stack,
  config::InstanceConfig,
  protocol::{Operation, ResultStatus, ServerMessage},
  runner::{CommandOutput, CommandRunner, CommandSpec, OsRelease, SysEnv},
  state::{ControlState, HistoryEntry},
};

/// Scripted mock runner recording every command and returning queued responses.
#[derive(Debug, Default, Clone)]
pub(crate) struct MockRunner {
  /// Queued outputs popped in FIFO order.
  responses: Arc<Mutex<VecDeque<Result<CommandOutput>>>>,
  /// Recorded command specifications.
  calls: Arc<Mutex<Vec<CommandSpec>>>,
}

impl MockRunner {
  /// Pushes a successful stdout response onto the queue.
  pub(crate) fn push_ok(&self, stdout: impl Into<String>) {
    if let Ok(mut queue) = self.responses.lock() {
      queue.push_back(Ok(CommandOutput {
        status_code: 0,
        stdout: stdout.into(),
        stderr: String::new(),
      }));
    }
  }

  /// Pushes a failing exit code response onto the queue.
  pub(crate) fn push_err_code(&self, code: i32, stderr: impl Into<String>) {
    if let Ok(mut queue) = self.responses.lock() {
      queue.push_back(Ok(CommandOutput {
        status_code: code,
        stdout: String::new(),
        stderr: stderr.into(),
      }));
    }
  }

  /// Pushes an internal runner spawn error onto the queue.
  pub(crate) fn push_spawn_err(&self, msg: impl Into<String>) {
    if let Ok(mut queue) = self.responses.lock() {
      queue.push_back(Err(anyhow::anyhow!("{}", msg.into())));
    }
  }

  /// Returns a snapshot of all recorded [`CommandSpec`] calls.
  #[must_use]
  pub(crate) fn recorded(&self) -> Vec<CommandSpec> {
    self
      .calls
      .lock()
      .map_or_else(|_| Vec::new(), |calls| calls.clone())
  }

  /// Asserts that every scripted response in the mock queue was consumed.
  #[expect(
    clippy::panic,
    reason = "Leftover unconsumed mock responses indicate a stale or incomplete fixture"
  )]
  pub(crate) fn assert_drained(&self) {
    if let Ok(queue) = self.responses.lock()
      && !queue.is_empty()
    {
      panic!("Expected empty mock queue, {} responses left", queue.len());
    }
  }
}

impl CommandRunner for MockRunner {
  #[expect(
    clippy::panic,
    reason = "Unqueued mock command indicates a broken test fixture"
  )]
  fn run(&self, spec: &CommandSpec) -> impl Future<Output = Result<CommandOutput>> + Send {
    if let Ok(mut calls) = self.calls.lock() {
      calls.push(spec.clone());
    }
    let next = self
      .responses
      .lock()
      .ok()
      .and_then(|mut queue| queue.pop_front())
      .unwrap_or_else(|| {
        panic!(
          "No mock response queued for {} {:?}",
          spec.program, spec.args
        );
      });
    std::future::ready(next)
  }
}

/// Asserts that `result` is `Err` whose formatted error chain contains `needle`.
#[expect(
  clippy::panic,
  reason = "Helper panics with full error chain on mismatch inside unit tests"
)]
pub(crate) fn assert_err_contains<T>(result: Result<T>, needle: &str) {
  match result {
    Ok(_) => panic!("Expected Err containing {needle:?}, got Ok"),
    Err(err) => {
      let msg = format!("{err:#}");
      assert!(
        msg.contains(needle),
        "Expected error containing {needle:?}, got {msg:?}"
      );
    }
  }
}

/// Deterministic mock environment.
#[derive(Debug, Clone, Copy)]
pub(crate) struct MockEnv {
  /// Fixed Unix timestamp.
  pub(crate) now: u64,
}

impl SysEnv for MockEnv {
  fn effective_uid(&self) -> impl Future<Output = Result<u32>> + Send {
    std::future::ready(Ok(2000))
  }

  fn os_release(&self) -> impl Future<Output = Result<OsRelease>> + Send {
    std::future::ready(Ok(OsRelease {
      id: "debian".to_owned(),
      version_id: "13".to_owned(),
      version_codename: "trixie".to_owned(),
    }))
  }

  fn now_unix(&self) -> u64 {
    self.now
  }
}

fn test_config(app_dir: &Path, stacks: Vec<Stack>) -> Result<InstanceConfig> {
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, stacks);
  cfg.app_dir = app_dir.to_path_buf();
  cfg.home_dir = app_dir.to_path_buf();
  cfg.lock_path = app_dir.join("botge.lock");
  Ok(cfg)
}

fn digest(ch: char) -> Result<ImageDigest> {
  ImageDigest::parse(&format!("sha256:{}", ch.to_string().repeat(64)))
}

#[test]
fn compose_files_env_and_ps_parser_handle_variants() -> Result<()> {
  let dir = tempdir()?;
  let mut cfg = test_config(dir.path(), vec![Stack::Activity, Stack::Chemistry])?;
  assert_eq!(compose_files(&cfg).len(), 3);
  fs::write(dir.path().join("compose.override.yaml"), "services: {}\n")?;
  assert_eq!(compose_files(&cfg).len(), 4);

  let mut state = ControlState::default();
  let bot_ref = ImageRef::from_service_digest(DeployService::Botge, &digest('a')?);
  state.record_deploy(
    DeployService::Botge,
    HistoryEntry {
      image: bot_ref.clone(),
      deployed_at_unix: 10,
      peer_uid: None,
      peer_pid: None,
    },
    5,
  );
  let override_img = format!("mrewy/botge@{}", digest('b')?);
  let env = compose_env(&cfg, &state, Some((DeployService::Botge, &override_img)));
  assert_eq!(
    env.get("BOTGE_IMAGE").map(String::as_str),
    Some(override_img.as_str())
  );
  assert_eq!(
    env.get("DOCKER_HOST").map(String::as_str),
    Some("unix:///run/user/2000/docker.sock")
  );
  cfg.stacks.clear();
  assert_eq!(
    compose_env(&cfg, &state, None)
      .get("BOTGE_IMAGE")
      .map(String::as_str),
    Some(bot_ref.as_str())
  );

  assert_eq!(parse_ps_containers("  ").len(), 0);
  assert_eq!(parse_ps_containers(r#"[{"Name":"botge"}]"#).len(), 1);
  assert_eq!(
    parse_ps_containers("{\"Name\":\"botge\"}\n{\"Name\":\"nginx\"}\n").len(),
    2
  );
  Ok(())
}

#[tokio::test]
async fn engine_executes_up_stop_status_logs_and_prune() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_config(dir.path(), vec![Stack::Quantum])?;
  let runner = MockRunner::default();
  let engine = ControlEngine::new(cfg, runner.clone(), MockEnv { now: 1234 });
  let mut sink = Vec::new();

  runner.push_ok("Started\n");
  let up = engine
    .execute(&Operation::Up, PeerInfo::default(), &mut sink)
    .await;
  assert!(matches!(
    up,
    ServerMessage::Result {
      status: ResultStatus::Ok,
      ..
    }
  ));

  runner.push_err_code(1, "boom");
  let (status, message) = result_of(
    &engine
      .execute(&Operation::Up, PeerInfo::default(), &mut sink)
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("docker compose up exited"), "{message}");

  runner.push_ok("");
  let stop = engine
    .execute(&Operation::Stop, PeerInfo::default(), &mut sink)
    .await;
  assert!(matches!(
    stop,
    ServerMessage::Result {
      status: ResultStatus::Ok,
      ..
    }
  ));

  runner.push_ok(r#"[{"Name":"botge","State":"running"}]"#);
  let status = engine
    .execute(&Operation::Status, PeerInfo::default(), &mut sink)
    .await;
  assert!(matches!(
    status,
    ServerMessage::Result {
      status: ResultStatus::Ok,
      data: Some(_),
      ..
    }
  ));

  runner.push_ok("line1\nline2\n");
  let logs = engine
    .execute(
      &Operation::Logs {
        service: LogService::Botge,
        lines: Some(50),
      },
      PeerInfo::default(),
      &mut sink,
    )
    .await;
  assert!(matches!(
    logs,
    ServerMessage::Result {
      status: ResultStatus::Ok,
      ..
    }
  ));
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn engine_executes_prune_with_protected_history() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_config(dir.path(), vec![Stack::Quantum])?;
  let runner = MockRunner::default();
  let engine = ControlEngine::new(cfg, runner.clone(), MockEnv { now: 1234 });
  let mut sink = Vec::new();

  // Prune retains pinned and running images, removes stale one.
  let kept = ImageRef::from_service_digest(DeployService::Botge, &digest('a')?);
  let unused_img = ImageRef::from_service_digest(DeployService::Botge, &digest('b')?);
  let mut state = ControlState::default();
  state.record_deploy(
    DeployService::Botge,
    HistoryEntry {
      image: kept.clone(),
      deployed_at_unix: 100,
      peer_uid: None,
      peer_pid: None,
    },
    5,
  );
  state.save_atomic(&engine.state_path())?;

  runner.push_ok("sha256:kept-id\n"); // docker image inspect kept
  runner.push_ok("cid1\n"); // ps -aq
  runner.push_ok("sha256:kept-id\n"); // container inspect
  runner.push_ok(format!(
    "{kept} sha256:kept-id\n{unused_img} sha256:unused-id\n"
  )); // images botge
  runner.push_ok(""); // rmi unused-id
  runner.push_ok(""); // images quantum
  runner.push_ok(""); // images chemistry
  runner.push_ok(""); // images analysis
  runner.push_ok(""); // images robotics
  runner.push_ok(""); // images orbital
  let prune = engine
    .execute(&Operation::Prune, PeerInfo::default(), &mut sink)
    .await;
  let ServerMessage::Result {
    status: ResultStatus::Ok,
    data: Some(data),
    ..
  } = prune
  else {
    anyhow::bail!("Expected Ok prune result");
  };
  assert_eq!(data.get("removed"), Some(&json!([unused_img.as_str()])));
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn engine_handles_deploy_skip_and_refuses_a_deploy_without_a_digest() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_config(dir.path(), vec![])?;
  let runner = MockRunner::default();
  let engine = ControlEngine::new(cfg, runner.clone(), MockEnv { now: 500 });
  let mut sink = Vec::new();
  let peer = PeerInfo {
    uid: Some(1000),
    pid: Some(42),
  };

  // Unconfigured quantum sidecar skips cleanly.
  runner.push_ok("nginx\nbotge\n");
  let skip = engine
    .execute(
      &Operation::Deploy {
        service: DeployService::Quantum,
        digest: Some(digest('a')?),
      },
      peer,
      &mut sink,
    )
    .await;
  assert!(matches!(
    skip,
    ServerMessage::Result {
      status: ResultStatus::Ok,
      data: Some(_),
      ..
    }
  ));

  // A deploy with no digest and none pinned is refused; there is no unpinned deploy.
  let denied = engine
    .execute(
      &Operation::Deploy {
        service: DeployService::Botge,
        digest: None,
      },
      peer,
      &mut sink,
    )
    .await;
  assert!(matches!(
    denied,
    ServerMessage::Result {
      status: ResultStatus::Denied,
      ..
    }
  ));
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn engine_verifies_digest_deploys_and_auto_rollbacks() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_config(dir.path(), vec![])?;
  let runner = MockRunner::default();
  let engine = ControlEngine::new(cfg, runner.clone(), MockEnv { now: 500 });
  let mut sink = Vec::new();
  let peer = PeerInfo {
    uid: Some(1000),
    pid: Some(42),
  };

  // Digest deploy #1 succeeds and records state.
  let d1 = digest('1')?;
  let ref1 = ImageRef::from_service_digest(DeployService::Botge, &d1);
  runner.push_ok(format!(
    r#"{{"services":{{"botge":{{"image":"{ref1}"}}}}}}"#
  ));
  runner.push_ok("Upgraded\n");
  runner.push_ok("cid1\n");
  runner.push_ok(format!("{ref1}\nhealthy\n"));
  let ok1 = engine
    .execute(
      &Operation::Deploy {
        service: DeployService::Botge,
        digest: Some(d1),
      },
      peer,
      &mut sink,
    )
    .await;
  assert!(matches!(
    ok1,
    ServerMessage::Result {
      status: ResultStatus::Ok,
      ..
    }
  ));

  // Digest deploy #2 fails health check -> auto-rollbacks to ref1 and returns Error.
  let d2 = digest('2')?;
  let ref2 = ImageRef::from_service_digest(DeployService::Botge, &d2);
  runner.push_ok(format!(
    r#"{{"services":{{"botge":{{"image":"{ref2}"}}}}}}"#
  ));
  runner.push_ok("Started\n");
  runner.push_ok("cid2\n");
  runner.push_ok(format!("{ref2}\nunhealthy\n"));
  runner.push_ok(format!(
    r#"{{"services":{{"botge":{{"image":"{ref1}"}}}}}}"#
  )); // rollback: compose config
  runner.push_ok("Restored\n"); // rollback: up --wait
  runner.push_ok("cid1\n"); // rollback: ps -q
  runner.push_ok(format!("{ref1}\nhealthy\n")); // rollback: inspect
  let (status, message) = result_of(
    &engine
      .execute(
        &Operation::Deploy {
          service: DeployService::Botge,
          digest: Some(d2),
        },
        peer,
        &mut sink,
      )
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("Failed to deploy botge"), "{message}");
  let saved = ControlState::load(&engine.state_path())?;
  assert_eq!(saved.current(DeployService::Botge), Some(&ref1));

  // Re-applying pinned deploy without digest re-uses ref1 and runs verification.
  runner.push_ok(format!(
    r#"{{"services":{{"botge":{{"image":"{ref1}"}}}}}}"#
  ));
  runner.push_ok("Reapplied\n");
  runner.push_ok("cid1\n");
  runner.push_ok(format!("{ref1}\nhealthy\n"));
  let reapply = engine
    .execute(
      &Operation::Deploy {
        service: DeployService::Botge,
        digest: None,
      },
      peer,
      &mut sink,
    )
    .await;
  assert!(matches!(
    reapply,
    ServerMessage::Result {
      status: ResultStatus::Ok,
      ..
    }
  ));
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn engine_handles_manual_rollback_and_error_paths() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_config(dir.path(), vec![])?;
  let runner = MockRunner::default();
  let engine = ControlEngine::new(cfg, runner.clone(), MockEnv { now: 900 });
  let mut sink = Vec::new();

  // Rollback with no history fails.
  let no_hist = engine
    .execute(
      &Operation::Rollback {
        service: DeployService::Botge,
        digest: None,
      },
      PeerInfo::default(),
      &mut sink,
    )
    .await;
  assert!(matches!(
    no_hist,
    ServerMessage::Result {
      status: ResultStatus::Denied,
      ..
    }
  ));

  // Seed two verified deploys, then roll back to d1.
  let d1 = digest('a')?;
  let d2 = digest('b')?;
  let ref1 = ImageRef::from_service_digest(DeployService::Botge, &d1);
  let ref2 = ImageRef::from_service_digest(DeployService::Botge, &d2);
  let mut state = ControlState::default();
  state.record_deploy(
    DeployService::Botge,
    HistoryEntry {
      image: ref1.clone(),
      deployed_at_unix: 100,
      peer_uid: None,
      peer_pid: None,
    },
    5,
  );
  state.record_deploy(
    DeployService::Botge,
    HistoryEntry {
      image: ref2,
      deployed_at_unix: 200,
      peer_uid: None,
      peer_pid: None,
    },
    5,
  );
  state.save_atomic(&engine.state_path())?;

  runner.push_ok(format!(
    r#"{{"services":{{"botge":{{"image":"{ref1}"}}}}}}"#
  ));
  runner.push_ok("Rolled back\n");
  runner.push_ok("cid1\n");
  runner.push_ok(format!("{ref1}\nhealthy\n"));
  let rb = engine
    .execute(
      &Operation::Rollback {
        service: DeployService::Botge,
        digest: None,
      },
      PeerInfo::default(),
      &mut sink,
    )
    .await;
  assert!(matches!(
    rb,
    ServerMessage::Result {
      status: ResultStatus::Ok,
      ..
    }
  ));
  assert_eq!(
    ControlState::load(&engine.state_path())?.current(DeployService::Botge),
    Some(&ref1)
  );

  // Spawn error on `up` surfaces cleanly.
  runner.push_spawn_err("docker missing");
  let (status, message) = result_of(
    &engine
      .execute(&Operation::Up, PeerInfo::default(), &mut sink)
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("docker missing"), "{message}");
  assert_ne!(runner.recorded().len(), 0);
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn engine_handles_remaining_error_branches() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_config(dir.path(), vec![])?;
  let runner = MockRunner::default();
  let engine = ControlEngine::new(cfg, runner.clone(), MockEnv { now: 900 });
  let mut sink = Vec::new();

  // Stop, Status, Logs, Prune failures.
  runner.push_err_code(1, "stop err");
  let (status, message) = result_of(
    &engine
      .execute(&Operation::Stop, PeerInfo::default(), &mut sink)
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("docker compose stop exited"), "{message}");

  runner.push_err_code(1, "ps err");
  let (status, message) = result_of(
    &engine
      .execute(&Operation::Status, PeerInfo::default(), &mut sink)
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("docker compose ps"), "{message}");

  runner.push_err_code(1, "logs err");
  let (status, message) = result_of(
    &engine
      .execute(
        &Operation::Logs {
          service: LogService::Botge,
          lines: None,
        },
        PeerInfo::default(),
        &mut sink,
      )
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("docker compose logs"), "{message}");

  runner.push_err_code(1, "ps -aq err");
  let (status, message) = result_of(
    &engine
      .execute(&Operation::Prune, PeerInfo::default(), &mut sink)
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("docker compose ps -aq"), "{message}");
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn engine_handles_compose_mismatch_and_corrupt_state() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_config(dir.path(), vec![])?;
  let runner = MockRunner::default();
  let engine = ControlEngine::new(cfg, runner.clone(), MockEnv { now: 900 });
  let mut sink = Vec::new();

  // Compose image mismatch on digest deploy.
  let d1 = digest('d')?;
  runner.push_ok(r#"{"services":{"botge":{"image":"mrewy/botge:latest"}}}"#);
  let (status, message) = result_of(
    &engine
      .execute(
        &Operation::Deploy {
          service: DeployService::Botge,
          digest: Some(d1.clone()),
        },
        PeerInfo::default(),
        &mut sink,
      )
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("mrewy/botge:latest"), "{message}");

  // Digest deploy fails during `compose up` with no previous image.
  let ref1 = ImageRef::from_service_digest(DeployService::Botge, &d1);
  runner.push_ok(format!(
    r#"{{"services":{{"botge":{{"image":"{ref1}"}}}}}}"#
  ));
  runner.push_err_code(1, "pull err");
  let (status, message) = result_of(
    &engine
      .execute(
        &Operation::Deploy {
          service: DeployService::Botge,
          digest: Some(d1),
        },
        PeerInfo::default(),
        &mut sink,
      )
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("compose up exited"), "{message}");

  // Corrupt state.json surfaces Error on Up.
  fs::write(engine.state_path(), "{bad-json")?;
  let (status, message) = result_of(
    &engine
      .execute(&Operation::Up, PeerInfo::default(), &mut sink)
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("Failed to parse state file"), "{message}");
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn engine_covers_sidecar_verify_rollback_and_spawn_error_paths() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_config(dir.path(), vec![Stack::Chemistry])?;
  let runner = MockRunner::default();
  let engine = ControlEngine::new(cfg, runner.clone(), MockEnv { now: 900 });
  let mut sink = Vec::new();
  let d1 = digest('e')?;
  let d2 = digest('f')?;
  let ref1 = ImageRef::from_service_digest(DeployService::Chemistry, &d1);
  let ref2 = ImageRef::from_service_digest(DeployService::Chemistry, &d2);

  // Chemistry sidecar configured and deployed.
  runner.push_ok("nginx\nbotge\nchemistry\n");
  runner.push_ok(format!(
    r#"{{"services":{{"chemistry":{{"image":"{ref1}"}}}}}}"#
  ));
  runner.push_ok("");
  runner.push_ok("cid-chem\n");
  runner.push_ok(format!("{ref1}\nhealthy\n"));
  assert!(matches!(
    engine
      .execute(
        &Operation::Deploy {
          service: DeployService::Chemistry,
          digest: Some(d1),
        },
        PeerInfo::default(),
        &mut sink,
      )
      .await,
    ServerMessage::Result {
      status: ResultStatus::Ok,
      ..
    }
  ));

  // Verify empty container triggers auto-rollback (compose config err), then stops chemistry.
  runner.push_ok("nginx\nbotge\nchemistry\n");
  runner.push_ok(format!(
    r#"{{"services":{{"chemistry":{{"image":"{ref2}"}}}}}}"#
  ));
  runner.push_ok("");
  runner.push_ok(""); // empty `ps -q`
  runner.push_err_code(1, "rollback exit err"); // rollback compose config fail
  runner.push_ok(""); // compose stop chemistry
  let (status, message) = result_of(
    &engine
      .execute(
        &Operation::Deploy {
          service: DeployService::Chemistry,
          digest: Some(d2.clone()),
        },
        PeerInfo::default(),
        &mut sink,
      )
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("chemistry was stopped"), "{message}");

  // Verify auto-rollback spawn error also attempts to stop chemistry and reports stop result.
  runner.push_ok("nginx\nbotge\nchemistry\n");
  runner.push_ok(format!(
    r#"{{"services":{{"chemistry":{{"image":"{ref2}"}}}}}}"#
  ));
  runner.push_ok("");
  runner.push_ok("cid-2\n");
  runner.push_ok(format!("{ref2}\nunhealthy\n"));
  runner.push_spawn_err("rollback spawn err"); // rollback compose config spawn error
  runner.push_err_code(1, "stop fail"); // stop failure
  let (status, message) = result_of(
    &engine
      .execute(
        &Operation::Deploy {
          service: DeployService::Chemistry,
          digest: Some(d2),
        },
        PeerInfo::default(),
        &mut sink,
      )
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("and to stop chemistry"), "{message}");
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn engine_covers_spawn_errors_on_stop_status_logs_and_prune() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_config(dir.path(), vec![Stack::Chemistry])?;
  let runner = MockRunner::default();
  let engine = ControlEngine::new(cfg, runner.clone(), MockEnv { now: 900 });
  let mut sink = Vec::new();

  // Spawn errors on Stop, Status, Logs, Prune (docker images).
  runner.push_spawn_err("stop spawn");
  let (status, message) = result_of(
    &engine
      .execute(&Operation::Stop, PeerInfo::default(), &mut sink)
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("stop spawn"), "{message}");

  runner.push_spawn_err("status spawn");
  let (status, message) = result_of(
    &engine
      .execute(&Operation::Status, PeerInfo::default(), &mut sink)
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("status spawn"), "{message}");

  runner.push_spawn_err("logs spawn");
  let (status, message) = result_of(
    &engine
      .execute(
        &Operation::Logs {
          service: LogService::Botge,
          lines: None,
        },
        PeerInfo::default(),
        &mut sink,
      )
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("logs spawn"), "{message}");

  runner.push_ok(""); // ps -aq
  runner.push_err_code(1, "images err");
  let (status, message) = result_of(
    &engine
      .execute(&Operation::Prune, PeerInfo::default(), &mut sink)
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("docker images"), "{message}");
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn engine_covers_explicit_rollback_corrupt_state_and_prune_edge_cases() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_config(dir.path(), vec![])?;
  let runner = MockRunner::default();
  let engine = ControlEngine::new(cfg.clone(), runner.clone(), MockEnv { now: 1234 });
  let mut sink = Vec::new();

  // Corrupt state.json returns ResultStatus::Error across all operations.
  fs::write(cfg.app_dir.join("state.json"), "{bad-json")?;
  let digest = ImageDigest::parse(&format!("sha256:{}", "a".repeat(64)))?;
  for op in [
    Operation::Up,
    Operation::Stop,
    Operation::Deploy {
      service: DeployService::Botge,
      digest: Some(digest.clone()),
    },
    Operation::Rollback {
      service: DeployService::Botge,
      digest: Some(digest.clone()),
    },
    Operation::Status,
    Operation::Logs {
      service: LogService::Botge,
      lines: Some(5),
    },
    Operation::Prune,
  ] {
    let (status, message) = result_of(&engine.execute(&op, PeerInfo::default(), &mut sink).await);
    assert_eq!(status, ResultStatus::Error);
    assert!(message.contains("Failed to parse state file"), "{message}");
  }
  fs::remove_file(cfg.app_dir.join("state.json"))?;

  // Explicit `rollback --to <digest>` is refused outside the history, then accepted inside it.
  let expected_ref = ImageRef::from_service_digest(DeployService::Botge, &digest);
  let rollback_to = Operation::Rollback {
    service: DeployService::Botge,
    digest: Some(digest.clone()),
  };
  assert_matches!(
    engine
      .execute(&rollback_to, PeerInfo::default(), &mut sink)
      .await,
    ServerMessage::Result {
      status: ResultStatus::Denied,
      ..
    }
  );
  let mut seeded = ControlState::default();
  seeded.record_deploy(
    DeployService::Botge,
    HistoryEntry {
      image: expected_ref.clone(),
      deployed_at_unix: 1,
      peer_uid: None,
      peer_pid: None,
    },
    5,
  );
  seeded.save_atomic(&engine.state_path())?;
  runner.push_ok(format!(
    r#"{{"services":{{"botge":{{"image":"{expected_ref}"}}}}}}"#
  )); // compose config
  runner.push_ok(""); // up -d
  runner.push_ok("cid1\n"); // ps -q
  runner.push_ok(format!("{expected_ref}\nhealthy\n")); // inspect
  assert_matches!(
    engine
      .execute(
        &Operation::Rollback {
          service: DeployService::Botge,
          digest: Some(digest.clone()),
        },
        PeerInfo::default(),
        &mut sink,
      )
      .await,
    ServerMessage::Result {
      status: ResultStatus::Ok,
      ..
    }
  );

  // Sidecar service_configured error on Quantum deploy.
  runner.push_err_code(1, "compose config err");
  let (status, message) = result_of(
    &engine
      .execute(
        &Operation::Deploy {
          service: DeployService::Quantum,
          digest: Some(digest),
        },
        PeerInfo::default(),
        &mut sink,
      )
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("docker compose config"), "{message}");
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn engine_covers_deploy_spawn_rollback_and_prune_edge_cases() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_config(dir.path(), vec![])?;
  let runner = MockRunner::default();
  let engine = ControlEngine::new(cfg, runner.clone(), MockEnv { now: 1234 });
  let mut sink = Vec::new();
  let digest = ImageDigest::parse(&format!("sha256:{}", "a".repeat(64)))?;
  let expected_ref = ImageRef::from_service_digest(DeployService::Botge, &digest);

  // Deploy `up` spawn error with no previous image.
  runner.push_ok(format!(
    r#"{{"services":{{"botge":{{"image":"{expected_ref}"}}}}}}"#
  )); // compose config
  runner.push_spawn_err("up spawn failed"); // up -d
  let (status, message) = result_of(
    &engine
      .execute(
        &Operation::Deploy {
          service: DeployService::Botge,
          digest: Some(digest),
        },
        PeerInfo::default(),
        &mut sink,
      )
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("up spawn failed"), "{message}");

  // Prune: docker images spawn error.
  runner.push_ok(""); // ps -aq
  runner.push_spawn_err("images spawn err");
  let (status, message) = result_of(
    &engine
      .execute(&Operation::Prune, PeerInfo::default(), &mut sink)
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("images spawn err"), "{message}");
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn engine_covers_prune_filtering_and_state_persist_err() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_config(dir.path(), vec![])?;
  let runner = MockRunner::default();
  let engine = ControlEngine::new(cfg.clone(), runner.clone(), MockEnv { now: 1234 });
  let mut sink = Vec::new();
  let digest = ImageDigest::parse(&format!("sha256:{}", "a".repeat(64)))?;
  let expected_ref = ImageRef::from_service_digest(DeployService::Botge, &digest);

  // Prune: blank lines, single-token lines, protected image ID, rmi failure, inspect edge cases.
  runner.push_ok("c1 c2 c3\n"); // ps -aq
  runner.push_err_code(1, "inspect failed"); // c1 inspect nonzero
  runner.push_ok("\n"); // c2 inspect empty
  runner.push_ok("img-keep\n"); // c3 inspect image ID
  runner.push_ok(format!(
    "\nmalformed-single-token\n{expected_ref} img-keep\ngcr.io/mrewy/botge@sha256:{} img-del-fail\ngcr.io/mrewy/botge@sha256:{} img-spawn-err\n",
    "b".repeat(64),
    "c".repeat(64)
  ));
  runner.push_err_code(1, "rmi failed");
  runner.push_spawn_err("rmi spawn err");
  runner.push_ok(""); // images quantum
  runner.push_ok(""); // images chemistry
  runner.push_ok(""); // images analysis
  runner.push_ok(""); // images robotics
  runner.push_ok(""); // images orbital
  assert_matches!(
    engine
      .execute(&Operation::Prune, PeerInfo::default(), &mut sink)
      .await,
    ServerMessage::Result {
      status: ResultStatus::Ok,
      ..
    }
  );

  // Deploy fails early when state.json cannot be read (directory at state.json).
  let state_dir = dir.path().join("state_dir");
  fs::create_dir_all(state_dir.join("state.json"))?;
  let mut bad_state_cfg = cfg;
  bad_state_cfg.app_dir = state_dir;
  let bad_state_engine = ControlEngine::new(bad_state_cfg, runner.clone(), MockEnv { now: 1234 });
  let digest_d = ImageDigest::parse(&format!("sha256:{}", "d".repeat(64)))?;
  let (status, message) = result_of(
    &bad_state_engine
      .execute(
        &Operation::Deploy {
          service: DeployService::Botge,
          digest: Some(digest_d),
        },
        PeerInfo::default(),
        &mut sink,
      )
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("Failed to read state file"), "{message}");
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn engine_covers_prune_sidecar_error() -> Result<()> {
  let dir = tempdir()?;
  let cfg = test_config(dir.path(), vec![])?;
  let runner = MockRunner::default();
  let engine = ControlEngine::new(cfg, runner.clone(), MockEnv { now: 1234 });
  let mut sink = Vec::new();
  let digest = ImageDigest::parse(&format!("sha256:{}", "a".repeat(64)))?;
  let expected_ref = ImageRef::from_service_digest(DeployService::Botge, &digest);

  // `collect_running_images` handles image inspect failure/empty, and `exec_prune` handles quantum/chemistry error.
  let mut state2 = ControlState::default();
  state2.record_deploy(
    DeployService::Botge,
    HistoryEntry {
      image: expected_ref,
      deployed_at_unix: 100,
      peer_uid: None,
      peer_pid: None,
    },
    5,
  );
  state2.save_atomic(&engine.state_path())?;
  runner.push_err_code(1, "image inspect missing");
  runner.push_ok(""); // ps -aq
  runner.push_ok(""); // images botge
  runner.push_err_code(1, "quantum images err");
  let (status, message) = result_of(
    &engine
      .execute(&Operation::Prune, PeerInfo::default(), &mut sink)
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("docker images"), "{message}");
  runner.assert_drained();
  Ok(())
}

/// Queues the four responses of one verified start: compose config, `up --wait`, `ps -q` and an
/// inspect reporting `health`.
fn push_start(runner: &MockRunner, image: &ImageRef, health: &str) {
  runner.push_ok(format!(
    r#"{{"services":{{"botge":{{"image":"{image}"}}}}}}"#
  ));
  runner.push_ok("");
  runner.push_ok("cid\n");
  runner.push_ok(format!("{image}\n{health}\n"));
}

/// Saves a state whose botge history is `images` deployed oldest first.
fn seed_history(engine: &ControlEngine<MockRunner, MockEnv>, images: &[&ImageRef]) -> Result<()> {
  let mut state = ControlState::default();
  for (at, image) in (1..).zip(images) {
    state.record_deploy(
      DeployService::Botge,
      HistoryEntry {
        image: (*image).clone(),
        deployed_at_unix: at,
        peer_uid: None,
        peer_pid: None,
      },
      5,
    );
  }
  state.save_atomic(&engine.state_path())
}

fn result_of(message: &ServerMessage) -> (ResultStatus, String) {
  match message {
    ServerMessage::Result {
      status, message, ..
    } => (*status, message.clone()),
    ServerMessage::Event { .. } | ServerMessage::Log { .. } => (ResultStatus::Error, String::new()),
  }
}

#[tokio::test]
async fn auto_rollback_runs_the_deploy_checks_and_stops_the_bot_when_it_fails() -> Result<()> {
  let dir = tempdir()?;
  let ref1 = ImageRef::from_service_digest(DeployService::Botge, &digest('1')?);
  let ref2 = ImageRef::from_service_digest(DeployService::Botge, &digest('2')?);
  let deploy2 = Operation::Deploy {
    service: DeployService::Botge,
    digest: Some(digest('2')?),
  };
  let mut sink = Vec::new();

  // The rollback goes through the same compose, health and image checks, without a pull.
  let runner = MockRunner::default();
  let engine = ControlEngine::new(
    test_config(dir.path(), vec![])?,
    runner.clone(),
    MockEnv { now: 1 },
  );
  seed_history(&engine, &[&ref1])?;
  push_start(&runner, &ref2, "unhealthy");
  push_start(&runner, &ref1, "healthy");
  let (status, message) = result_of(
    &engine
      .execute(&deploy2, PeerInfo::default(), &mut sink)
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.starts_with(&format!("Failed to deploy botge ({ref2}):")));
  let calls = runner.recorded();
  assert_eq!(calls.len(), 8);
  let rollback_up = calls.get(5).map_or_else(Vec::new, |spec| spec.args.clone());
  assert!(rollback_up.contains(&"--wait".to_owned()));
  assert!(!rollback_up.contains(&"--pull".to_owned()));
  assert!(
    calls
      .last()
      .is_some_and(|spec| spec.args.contains(&"inspect".to_owned()))
  );

  // A rollback that comes up on the wrong image or unhealthy stops the bot.
  for (rollback_health, stop_ok, expected) in [
    ("unhealthy", true, "so botge was stopped"),
    ("unhealthy", false, "and to stop botge"),
  ] {
    let runner = MockRunner::default();
    let engine = ControlEngine::new(
      test_config(dir.path(), vec![])?,
      runner.clone(),
      MockEnv { now: 1 },
    );
    seed_history(&engine, &[&ref1])?;
    push_start(&runner, &ref2, "unhealthy");
    push_start(&runner, &ref1, rollback_health);
    if stop_ok {
      runner.push_ok("");
    } else {
      runner.push_err_code(1, "stop failed");
    }
    let (status, message) = result_of(
      &engine
        .execute(&deploy2, PeerInfo::default(), &mut sink)
        .await,
    );
    assert_eq!(status, ResultStatus::Error);
    assert!(message.contains(expected), "{message}");
    let stop = runner
      .recorded()
      .last()
      .map_or_else(Vec::new, |spec| spec.args.clone());
    assert!(stop.ends_with(&["stop".to_owned(), "botge".to_owned()]));
    assert_eq!(
      ControlState::load(&engine.state_path())?.current(DeployService::Botge),
      Some(&ref1)
    );
  }

  // Compose resolving another image for the rollback also stops the bot; a stop that cannot
  // even start is reported too.
  let runner = MockRunner::default();
  let engine = ControlEngine::new(
    test_config(dir.path(), vec![])?,
    runner.clone(),
    MockEnv { now: 1 },
  );
  seed_history(&engine, &[&ref1])?;
  push_start(&runner, &ref2, "unhealthy");
  runner.push_ok(r#"{"services":{"botge":{"image":"other"}}}"#);
  runner.push_spawn_err("docker missing");
  let (status, message) = result_of(
    &engine
      .execute(&deploy2, PeerInfo::default(), &mut sink)
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.contains("and to stop botge"), "{message}");
  Ok(())
}

#[tokio::test]
async fn a_failed_redeploy_of_the_pinned_image_does_not_roll_back_to_itself() -> Result<()> {
  let dir = tempdir()?;
  let ref1 = ImageRef::from_service_digest(DeployService::Botge, &digest('1')?);
  let runner = MockRunner::default();
  let engine = ControlEngine::new(
    test_config(dir.path(), vec![])?,
    runner.clone(),
    MockEnv { now: 1 },
  );
  seed_history(&engine, &[&ref1])?;
  push_start(&runner, &ref1, "unhealthy");
  let mut sink = Vec::new();
  let (status, message) = result_of(
    &engine
      .execute(
        &Operation::Deploy {
          service: DeployService::Botge,
          digest: None,
        },
        PeerInfo::default(),
        &mut sink,
      )
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.starts_with(&format!("Failed to deploy botge ({ref1}):")));
  // Only the one deploy ran: no second start of the same image, and no stop.
  assert_eq!(runner.recorded().len(), 4);
  let events = String::from_utf8(sink)?;
  assert!(events.contains("No other verified image to restore for botge."));
  Ok(())
}

#[tokio::test]
async fn repeated_rollbacks_step_back_through_history() -> Result<()> {
  let dir = tempdir()?;
  let runner = MockRunner::default();
  let engine = ControlEngine::new(
    test_config(dir.path(), vec![])?,
    runner.clone(),
    MockEnv { now: 1 },
  );
  let [ref_a, ref_b, ref_c] = [digest('a')?, digest('b')?, digest('c')?]
    .map(|digest| ImageRef::from_service_digest(DeployService::Botge, &digest));
  seed_history(&engine, &[&ref_a, &ref_b, &ref_c])?;
  let rollback = Operation::Rollback {
    service: DeployService::Botge,
    digest: None,
  };
  let mut sink = Vec::new();

  for expected in [&ref_b, &ref_a] {
    push_start(&runner, expected, "healthy");
    let (status, message) = result_of(
      &engine
        .execute(&rollback, PeerInfo::default(), &mut sink)
        .await,
    );
    assert_eq!(status, ResultStatus::Ok);
    assert_eq!(message, format!("Rolled back botge ({expected})."));
    let state = ControlState::load(&engine.state_path())?;
    assert_eq!(state.current(DeployService::Botge), Some(expected));
    let history: Vec<_> = state
      .services
      .get(&DeployService::Botge)
      .into_iter()
      .flat_map(|service| service.history.iter().map(|entry| entry.image.clone()))
      .collect();
    assert_eq!(history, vec![ref_c.clone(), ref_b.clone(), ref_a.clone()]);
  }

  // Past the oldest entry there is nothing further back.
  let (status, message) = result_of(
    &engine
      .execute(&rollback, PeerInfo::default(), &mut sink)
      .await,
  );
  assert_eq!(status, ResultStatus::Denied);
  assert_eq!(message, "No older verified image recorded for botge.");

  // `--to` may jump forward again to any image in history.
  push_start(&runner, &ref_c, "healthy");
  let (status, _) = result_of(
    &engine
      .execute(
        &Operation::Rollback {
          service: DeployService::Botge,
          digest: Some(digest('c')?),
        },
        PeerInfo::default(),
        &mut sink,
      )
      .await,
  );
  assert_eq!(status, ResultStatus::Ok);
  Ok(())
}

/// An environment that puts a non-empty directory where `state.json` goes when a deploy reads the
/// clock, after the state was loaded, so saving it fails even for root.
#[derive(Debug, Clone)]
struct StateBreakingEnv {
  state_path: std::path::PathBuf,
}

impl SysEnv for StateBreakingEnv {
  fn effective_uid(&self) -> impl Future<Output = Result<u32>> + Send {
    MockEnv { now: 1 }.effective_uid()
  }

  fn os_release(&self) -> impl Future<Output = Result<OsRelease>> + Send {
    MockEnv { now: 1 }.os_release()
  }

  fn now_unix(&self) -> u64 {
    // A failure here leaves the save working, which the test's assertion then reports.
    let _broken = fs::create_dir_all(self.state_path.join("kept"));
    1
  }
}

#[tokio::test]
async fn a_verified_deploy_reports_a_state_file_it_cannot_save() -> Result<()> {
  let dir = tempdir()?;
  let config = test_config(dir.path(), vec![])?;
  let state_path = config.app_dir.join("state.json");
  let runner = MockRunner::default();
  let engine = ControlEngine::new(config, runner.clone(), StateBreakingEnv { state_path });
  let image = ImageRef::from_service_digest(DeployService::Botge, &digest('1')?);
  push_start(&runner, &image, "healthy");
  let (status, message) = result_of(
    &engine
      .execute(
        &Operation::Deploy {
          service: DeployService::Botge,
          digest: Some(digest('1')?),
        },
        PeerInfo::default(),
        &mut Vec::new(),
      )
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(message.starts_with("Failed to persist"), "{message}");
  Ok(())
}

#[tokio::test]
async fn a_deploy_whose_container_cannot_be_inspected_fails() -> Result<()> {
  let dir = tempdir()?;
  let runner = MockRunner::default();
  let engine = ControlEngine::new(
    test_config(dir.path(), vec![])?,
    runner.clone(),
    MockEnv { now: 1 },
  );
  let image = ImageRef::from_service_digest(DeployService::Botge, &digest('1')?);
  runner.push_ok(format!(
    r#"{{"services":{{"botge":{{"image":"{image}"}}}}}}"#
  ));
  runner.push_ok("");
  runner.push_ok("cid\n");
  runner.push_err_code(1, "no such container");
  let (status, message) = result_of(
    &engine
      .execute(
        &Operation::Deploy {
          service: DeployService::Botge,
          digest: Some(digest('1')?),
        },
        PeerInfo::default(),
        &mut Vec::new(),
      )
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(
    message.contains("docker inspect failed: no such container"),
    "{message}"
  );
  Ok(())
}

#[tokio::test]
async fn a_deploy_whose_container_runs_another_image_fails() -> Result<()> {
  let dir = tempdir()?;
  let runner = MockRunner::default();
  let engine = ControlEngine::new(
    test_config(dir.path(), vec![])?,
    runner.clone(),
    MockEnv { now: 1 },
  );
  let image = ImageRef::from_service_digest(DeployService::Botge, &digest('1')?);
  let other = ImageRef::from_service_digest(DeployService::Botge, &digest('2')?);
  runner.push_ok(format!(
    r#"{{"services":{{"botge":{{"image":"{image}"}}}}}}"#
  ));
  runner.push_ok("");
  runner.push_ok("cid\n");
  runner.push_ok(format!("{other}\nhealthy\n"));
  let (status, message) = result_of(
    &engine
      .execute(
        &Operation::Deploy {
          service: DeployService::Botge,
          digest: Some(digest('1')?),
        },
        PeerInfo::default(),
        &mut Vec::new(),
      )
      .await,
  );
  assert_eq!(status, ResultStatus::Error);
  assert!(
    message.contains(&format!(
      "Running botge image ({other}) or health (healthy)"
    )),
    "{message}"
  );
  Ok(())
}

#[tokio::test]
async fn deploy_and_rollback_append_signed_pqc_audit_entries() -> Result<()> {
  let dir = tempdir()?;
  let cfg_dir = dir.path().join("etc");
  let cfg = test_config(dir.path(), vec![])?;
  let runner = MockRunner::default();
  runner.push_ok(""); // chown -R app/.pqc
  drop(crate::admin::pqc::run_keygen(&runner, &cfg_dir, &cfg).await?);
  runner.push_ok(""); // chown -R state.chain.json
  let _ = crate::admin::pqc::run_audit_init(&runner, &cfg, 10).await?;

  let engine = ControlEngine::new(cfg.clone(), runner.clone(), MockEnv { now: 20 });
  let mut sink = Vec::new();
  let d1 = digest('1')?;
  let d2 = digest('2')?;
  let img1 = ImageRef::from_service_digest(DeployService::Botge, &d1);
  let img2 = ImageRef::from_service_digest(DeployService::Botge, &d2);

  for img in [&img1, &img2, &img1] {
    runner.push_ok(format!(r#"{{"services":{{"botge":{{"image":"{img}"}}}}}}"#));
    runner.push_ok("");
    runner.push_ok("cid\n");
    runner.push_ok(format!("{img}\nhealthy\n"));
  }

  let (s1, _) = result_of(
    &engine
      .execute(
        &Operation::Deploy {
          service: DeployService::Botge,
          digest: Some(d1),
        },
        PeerInfo::default(),
        &mut sink,
      )
      .await,
  );
  assert_eq!(s1, ResultStatus::Ok);
  let (s2, _) = result_of(
    &engine
      .execute(
        &Operation::Deploy {
          service: DeployService::Botge,
          digest: Some(d2),
        },
        PeerInfo::default(),
        &mut sink,
      )
      .await,
  );
  assert_eq!(s2, ResultStatus::Ok);
  let (s3, _) = result_of(
    &engine
      .execute(
        &Operation::Rollback {
          service: DeployService::Botge,
          digest: None,
        },
        PeerInfo::default(),
        &mut sink,
      )
      .await,
  );
  assert_eq!(s3, ResultStatus::Ok);
  assert_eq!(crate::admin::pqc::run_audit_verify(&cfg_dir, &cfg)?, 4);

  // Corrupt audit chain surfaces ResultStatus::Error without mutating state.json.
  let state_before = fs::read(cfg.app_dir.join("state.json"))?;
  fs::write(crate::admin::pqc::audit_chain_path(&cfg.app_dir), "{")?;
  runner.push_ok(format!(
    r#"{{"services":{{"botge":{{"image":"{img2}"}}}}}}"#
  ));
  runner.push_ok("");
  runner.push_ok("cid\n");
  runner.push_ok(format!("{img2}\nhealthy\n"));
  let (s_err, msg_err) = result_of(
    &engine
      .execute(
        &Operation::Deploy {
          service: DeployService::Botge,
          digest: Some(digest('2')?),
        },
        PeerInfo::default(),
        &mut sink,
      )
      .await,
  );
  assert_eq!(s_err, ResultStatus::Error);
  assert!(msg_err.contains("audit chain"), "{msg_err}");
  assert_eq!(fs::read(cfg.app_dir.join("state.json"))?, state_before);
  runner.assert_drained();
  Ok(())
}
