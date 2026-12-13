//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use std::{collections::BTreeMap, fs, path::PathBuf};

use anyhow::Result;
use clap::Parser as _;
use sha2::{Digest as _, Sha256};
use tempfile::tempdir;
use tokio::io::{AsyncReadExt as _, AsyncWriteExt as _, duplex};

use super::{
  build_socket_operation, dispatch, format_server_message, resolve_socket_path,
  run_socket_on_stream, serve_on_stream,
};
use crate::{
  InstanceName, Stack,
  admin::{HostPaths, config_path_for, update::ReleaseFetcher},
  cli::{Cli, Command},
  compose::tests::{MockRunner, assert_err_contains},
  config::InstanceConfig,
  lock::{ControlLock, LockMode},
  protocol::{Operation, PROTOCOL_VERSION, ResultStatus, ServerMessage, StreamKind},
  runner::{OsRelease, SysEnv},
};

/// Root mock environment.
struct AppRootEnv;

impl SysEnv for AppRootEnv {
  fn effective_uid(&self) -> impl Future<Output = Result<u32>> + Send {
    std::future::ready(Ok(0))
  }

  fn os_release(&self) -> impl Future<Output = Result<OsRelease>> + Send {
    std::future::ready(Ok(OsRelease {
      id: "ubuntu".to_owned(),
      version_id: "24.04".to_owned(),
      version_codename: "noble".to_owned(),
    }))
  }

  fn now_unix(&self) -> u64 {
    100
  }
}

/// Mock release fetcher.
#[derive(Default)]
struct AppMockFetcher {
  /// URL map.
  files: BTreeMap<String, Vec<u8>>,
}

impl ReleaseFetcher for AppMockFetcher {
  fn fetch_bytes(
    &self,
    url: &str,
    _bearer_token: Option<&str>,
    _accept: Option<&str>,
  ) -> impl Future<Output = Result<Vec<u8>>> + Send {
    let res = self
      .files
      .get(url)
      .cloned()
      .ok_or_else(|| anyhow::anyhow!("Missing URL {url}"));
    std::future::ready(res)
  }
}

/// Seeds `fetcher` with a valid GHCR token, OCI manifest, and layer blobs for `tag`.
fn seed_app_ghcr_release(fetcher: &mut AppMockFetcher, tag: &str, arch: &str) {
  let asset = crate::admin::update::binary_asset_name(arch);
  let payload = b"bin".to_vec();
  let digest = hex::encode(Sha256::digest(&payload));
  let sums = format!("{digest}  {asset}\n").into_bytes();
  let bin_dig = format!("sha256:{digest}");
  let sums_dig = format!("sha256:{}", hex::encode(Sha256::digest(&sums)));
  let bundle_dig = format!("sha256:{}", hex::encode(Sha256::digest(b"{}\n")));
  fetcher.files.insert(
    crate::admin::update::ghcr_token_url(),
    br#"{"token":"tok"}"#.to_vec(),
  );
  fetcher.files.insert(
    crate::admin::update::ghcr_manifest_url(tag),
    format!(
      r#"{{"layers":[{{"digest":"{bin_dig}","annotations":{{"org.opencontainers.image.title":"{asset}"}}}},{{"digest":"{sums_dig}","annotations":{{"org.opencontainers.image.title":"SHA256SUMS"}}}},{{"digest":"{bundle_dig}","annotations":{{"org.opencontainers.image.title":"{}"}}}}]}}"#,
      crate::admin::update::BUNDLE_ASSET
    )
    .into_bytes(),
  );
  fetcher
    .files
    .insert(crate::admin::update::ghcr_blob_url(&bin_dig), payload);
  fetcher
    .files
    .insert(crate::admin::update::ghcr_blob_url(&sums_dig), sums);
  fetcher.files.insert(
    crate::admin::update::ghcr_blob_url(&bundle_dig),
    b"{}\n".to_vec(),
  );
}

#[test]
fn socket_helpers_and_message_formatting_work() -> Result<()> {
  let cli_sock = Cli::try_parse_from(["botge-control", "--socket", "/tmp/x.sock", "status"])?;
  assert_eq!(
    resolve_socket_path(&cli_sock)?,
    PathBuf::from("/tmp/x.sock")
  );

  let cli_inst = Cli::try_parse_from(["botge-control", "--instance", "prod", "up"])?;
  assert_eq!(
    resolve_socket_path(&cli_inst)?,
    PathBuf::from("/run/botge-control/prod.sock")
  );

  assert_eq!(build_socket_operation(&cli_inst.command)?, Operation::Up);
  let cli_stop = Cli::try_parse_from(["botge-control", "stop"])?;
  assert_eq!(build_socket_operation(&cli_stop.command)?, Operation::Stop);
  assert!(
    Cli::try_parse_from(["botge-control", "deploy", "botge", "--unpinned"])
      .is_err_and(|err| err.to_string().contains("--unpinned"))
  );
  let cli_deploy = Cli::try_parse_from(["botge-control", "deploy", "botge"])?;
  assert!(matches!(
    build_socket_operation(&cli_deploy.command)?,
    Operation::Deploy { digest: None, .. }
  ));
  let cli_rb = Cli::try_parse_from(["botge-control", "rollback", "botge"])?;
  assert!(matches!(
    build_socket_operation(&cli_rb.command)?,
    Operation::Rollback { .. }
  ));
  let cli_logs = Cli::try_parse_from(["botge-control", "logs", "nginx", "--lines", "10"])?;
  assert!(matches!(
    build_socket_operation(&cli_logs.command)?,
    Operation::Logs {
      lines: Some(10),
      ..
    }
  ));
  let cli_prune = Cli::try_parse_from(["botge-control", "prune"])?;
  assert_eq!(
    build_socket_operation(&cli_prune.command)?,
    Operation::Prune
  );
  assert_err_contains(build_socket_operation(&Command::Inspect), "socket");

  let log_msg = ServerMessage::Log {
    v: PROTOCOL_VERSION,
    stream: StreamKind::Stdout,
    line: "hi".to_owned(),
  };
  assert_eq!(
    format_server_message(&log_msg, false),
    (Some("hi".to_owned()), None)
  );
  assert!(format_server_message(&log_msg, true).0.is_some());

  let ev_msg = ServerMessage::Event {
    v: PROTOCOL_VERSION,
    stage: "s".to_owned(),
    message: "m".to_owned(),
  };
  assert_eq!(
    format_server_message(&ev_msg, false),
    (None, Some("[s] m".to_owned()))
  );

  let res_msg = ServerMessage::result(
    ResultStatus::Ok,
    "done",
    Some(serde_json::json!({ "ok": true })),
  );
  let (out, err) = format_server_message(&res_msg, false);
  assert!(out.is_some());
  assert_eq!(err, Some("done".to_owned()));
  Ok(())
}

#[tokio::test]
async fn dispatch_executes_stack_access_inspect_and_serve() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.home_dir = paths.home_base.join("botge");
  cfg.app_dir = cfg.home_dir.join("botge");
  cfg.lock_path = dir.path().join("botge.lock");
  cfg.save_atomic(&config_path_for(&paths.config_dir, &cfg.name))?;

  let runner = MockRunner::default();
  let fetcher = AppMockFetcher::default();

  for argv in [
    vec!["botge-control", "stack", "enable", "quantum"],
    vec!["botge-control", "stack", "list"],
    vec!["botge-control", "stack", "sync"],
    vec!["botge-control", "stack", "disable", "quantum"],
  ] {
    // chown -h lock, compose rm --stop --force quantum, chown -R.
    let replies = ["sync", "enable", "disable"]
      .iter()
      .position(|action| argv.get(2) == Some(action));
    for _ in 0..replies.map_or(0, |at| at + 1) {
      runner.push_ok("");
    }
    let cli = Cli::try_parse_from(argv)?;
    dispatch(&cli, &paths, &runner, &AppRootEnv, &fetcher).await?;
  }
  assert_eq!(
    InstanceConfig::load(&config_path_for(&paths.config_dir, &cfg.name))?.stacks,
    Vec::<Stack>::new()
  );

  runner.push_ok("");
  dispatch(
    &Cli::try_parse_from(["botge-control", "access", "grant", "alice"])?,
    &paths,
    &runner,
    &AppRootEnv,
    &fetcher,
  )
  .await?;
  runner.push_ok("botge_trigger:x:2001:alice\n");
  dispatch(
    &Cli::try_parse_from(["botge-control", "access", "list"])?,
    &paths,
    &runner,
    &AppRootEnv,
    &fetcher,
  )
  .await?;
  runner.push_ok("");
  dispatch(
    &Cli::try_parse_from(["botge-control", "access", "revoke", "alice"])?,
    &paths,
    &runner,
    &AppRootEnv,
    &fetcher,
  )
  .await?;

  for _ in 0..5 {
    runner.push_ok("ok");
  }
  dispatch(
    &Cli::try_parse_from(["botge-control", "inspect"])?,
    &paths,
    &runner,
    &AppRootEnv,
    &fetcher,
  )
  .await?;

  // serve_on_stream handles Status over duplex.
  runner.push_ok("[]");
  let (mut client, server) = duplex(4096);
  client.write_all(b"{\"v\":1,\"op\":\"status\"}\n").await?;
  serve_on_stream("botge", &paths, &runner, &AppRootEnv, server).await?;
  let mut out = String::new();
  client.read_to_string(&mut out).await?;
  assert!(out.contains("\"status\":\"ok\""));

  // run_socket_on_stream handles Ok (text + json) and Error results.
  runner.push_ok("[]");
  let (client_ok, server_ok) = duplex(4096);
  let runner_bg = runner.clone();
  let serve_task = tokio::spawn(async move {
    serve_on_stream("botge", &paths, &runner_bg, &AppRootEnv, server_ok).await
  });
  let status_cli = Cli::try_parse_from(["botge-control", "--json", "status"])?;
  run_socket_on_stream(client_ok, &status_cli).await?;
  serve_task.await??;

  let (client_err, mut server_err) = duplex(1024);
  let err_writer = tokio::spawn(async move {
    server_err
      .write_all(b"{\"v\":1,\"type\":\"result\",\"status\":\"error\",\"message\":\"boom\"}\n")
      .await
  });
  let up_cli = Cli::try_parse_from(["botge-control", "up"])?;
  assert_err_contains(run_socket_on_stream(client_err, &up_cli).await, "boom");
  err_writer.await??;
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn dispatch_handles_setup_restore_update_teardown_and_errors() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("bin").join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let runner = MockRunner::default();
  let mut fetcher = AppMockFetcher::default();

  let setup_cli = Cli::try_parse_from(["botge-control", "setup", "bad!name"])?;
  assert_err_contains(
    dispatch(&setup_cli, &paths, &runner, &AppRootEnv, &fetcher).await,
    "Instance name ",
  );

  // SelfUpdate happy path + RefreshUnits.
  let arch = crate::admin::update::current_release_arch()?;
  seed_app_ghcr_release(&mut fetcher, "v1.0.0", arch);
  runner.push_ok(""); // gh attestation verify
  runner.push_ok(""); // botge-control refresh-units
  dispatch(
    &Cli::try_parse_from(["botge-control", "self-update", "--version", "v1.0.0"])?,
    &paths,
    &runner,
    &AppRootEnv,
    &fetcher,
  )
  .await?;
  dispatch(
    &Cli::try_parse_from(["botge-control", "refresh-units"])?,
    &paths,
    &runner,
    &AppRootEnv,
    &fetcher,
  )
  .await?;

  // Inspect failure & socket connect error.
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.home_dir = paths.home_base.join("botge");
  cfg.app_dir = cfg.home_dir.join("botge");
  cfg.lock_path = dir.path().join("botge.lock");
  cfg.save_atomic(&config_path_for(&paths.config_dir, &cfg.name))?;

  runner.push_err_code(3, "inactive");
  for _ in 0..4 {
    runner.push_ok("ok");
  }
  assert_err_contains(
    dispatch(
      &Cli::try_parse_from(["botge-control", "inspect"])?,
      &paths,
      &runner,
      &AppRootEnv,
      &fetcher,
    )
    .await,
    "One or more inspect checks failed",
  );

  // Restore happy path via dispatch.
  let bdir = dir.path().join("backup");
  fs::create_dir_all(&bdir)?;
  fs::write(bdir.join("botge.redb"), b"db")?;
  let db_hex = hex::encode(Sha256::digest(b"db"));
  fs::write(bdir.join("SHA256SUMS"), format!("{db_hex}  botge.redb\n"))?;
  runner.push_ok(""); // chown -h lock
  runner.push_ok(r#"{"services":{"botge":{"working_dir":"/app","environment":{}}}}"#);
  runner.push_ok(""); // chown -R stage_dir
  runner.push_ok(""); // chown -R staged_db
  runner.push_ok(""); // verify staged copy
  runner.push_ok(""); // stop
  runner.push_ok(""); // run install
  runner.push_ok(""); // run verify
  dispatch(
    &Cli::try_parse_from(["botge-control", "restore", &bdir.display().to_string()])?,
    &paths,
    &runner,
    &AppRootEnv,
    &fetcher,
  )
  .await?;
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn dispatch_handles_teardown_import_and_error_paths() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("bin").join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.home_dir = paths.home_base.join("botge");
  cfg.app_dir = cfg.home_dir.join("botge");
  cfg.lock_path = dir.path().join("botge.lock");
  cfg.save_atomic(&config_path_for(&paths.config_dir, &cfg.name))?;

  let runner = MockRunner::default();
  let fetcher = AppMockFetcher::default();

  // Teardown happy path via dispatch.
  runner.push_ok(""); // list-units
  runner.push_err_code(1, ""); // id -u
  runner.push_err_code(2, ""); // getent group trigger
  runner.push_err_code(2, ""); // getent group user
  runner.push_ok(""); // daemon-reload
  runner.push_ok(""); // reset-failed
  dispatch(
    &Cli::try_parse_from(["botge-control", "teardown", "botge", "--yes", "DELETE"])?,
    &paths,
    &runner,
    &AppRootEnv,
    &fetcher,
  )
  .await?;

  // ImportData happy path via dispatch.
  cfg.save_atomic(&config_path_for(&paths.config_dir, &cfg.name))?;
  let import_src = dir.path().join("import_src");
  fs::create_dir_all(&import_src)?;
  runner.push_ok("2000\n");
  runner.push_ok(""); // chown -h lock
  runner.push_ok(r#"{"services":{"botge":{"working_dir":"/app","environment":{}}}}"#);
  runner.push_ok(""); // chown -R stage_dir
  runner.push_ok(""); // chown -R staged files
  runner.push_ok(""); // stop
  runner.push_ok(""); // run
  dispatch(
    &Cli::try_parse_from([
      "botge-control",
      "import-data",
      &import_src.display().to_string(),
    ])?,
    &paths,
    &runner,
    &AppRootEnv,
    &fetcher,
  )
  .await?;

  for (argv, needle) in [
    (
      vec!["botge-control", "teardown", "botge", "--yes", "NO"],
      "DELETE",
    ),
    (vec!["botge-control", "backup", "/"], "existing backups"),
    (
      vec!["botge-control", "import-data", "/nonexistent-import"],
      "directory",
    ),
    (
      vec![
        "botge-control",
        "--socket",
        &dir.path().join("missing.sock").display().to_string(),
        "up",
      ],
      "connect",
    ),
  ] {
    let cli = Cli::try_parse_from(argv)?;
    assert_err_contains(
      dispatch(&cli, &paths, &runner, &AppRootEnv, &fetcher).await,
      needle,
    );
  }
  runner.assert_drained();
  Ok(())
}

/// Mock `BufRead` returning an I/O error for confirmation-prompt tests.
struct FailingBufRead;

impl std::io::Read for FailingBufRead {
  fn read(&mut self, _buf: &mut [u8]) -> std::io::Result<usize> {
    Err(std::io::Error::other("stdin failed"))
  }
}

impl std::io::BufRead for FailingBufRead {
  fn fill_buf(&mut self) -> std::io::Result<&[u8]> {
    Err(std::io::Error::other("stdin failed"))
  }
  fn consume(&mut self, _amt: usize) {}
}

#[tokio::test]
async fn dispatch_handles_setup_and_socket_helpers_and_errors() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("bin").join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let runner = MockRunner::default();
  let fetcher = AppMockFetcher::default();

  // Setup happy path via dispatch using MockRunner (avoids extra monomorphization).
  runner.push_ok(""); // apt update
  runner.push_ok(""); // apt install
  runner.push_ok(""); // apt remove
  runner.push_ok("amd64\n"); // dpkg
  runner.push_ok(""); // curl docker
  runner.push_ok(""); // curl gh
  runner.push_ok(""); // apt update
  runner.push_ok(""); // apt install
  runner.push_ok(""); // systemctl disable
  runner.push_err_code(1, "no user"); // resolve_uid: id -u
  runner.push_err_code(2, "no group"); // getent group
  runner.push_ok(""); // groupadd
  runner.push_err_code(1, "no user"); // id -u
  runner.push_ok(""); // useradd
  runner.push_err_code(2, "no trigger"); // getent trigger
  runner.push_ok(""); // groupadd trigger
  runner.push_ok(""); // enable-linger
  runner.push_ok(""); // start user@
  runner.push_err_code(3, "inactive"); // is-active docker.service
  runner.push_ok(""); // systemd-run
  runner.push_ok(""); // daemon-reload
  runner.push_ok(""); // enable docker
  runner.push_ok("[\"rootless\"]\n"); // docker info
  runner.push_ok(""); // docker compose version
  runner.push_ok(""); // chown
  runner.push_ok(""); // systemd-analyze
  runner.push_ok(""); // daemon-reload
  runner.push_ok(""); // enable socket
  runner.push_ok(""); // restart socket
  dispatch(
    &Cli::try_parse_from([
      "botge-control",
      "setup",
      "alpha",
      "--uid",
      "4300",
      "--stacks",
      "activity",
    ])?,
    &paths,
    &runner,
    &AppRootEnv,
    &fetcher,
  )
  .await?;

  // Env socket override, confirmation prompt, non-terminal error, and BorrowedEnv coverage.
  let env_cli = Cli::try_parse_from(["botge-control", "--instance", "alpha", "status"])?;
  assert_eq!(
    super::resolve_socket_path_with(&env_cli, Some(std::ffi::OsStr::new("/tmp/custom.sock")))?,
    PathBuf::from("/tmp/custom.sock")
  );
  let mut empty_sock_cli = Cli::try_parse_from(["botge-control", "--instance", "alpha", "status"])?;
  empty_sock_cli.socket = Some(PathBuf::new());
  assert_eq!(
    super::resolve_socket_path_with(&empty_sock_cli, None)?,
    PathBuf::from("/run/botge-control/alpha.sock")
  );
  assert_eq!(
    super::resolve_socket_path_with(&env_cli, Some(std::ffi::OsStr::new("")))?,
    PathBuf::from("/run/botge-control/alpha.sock")
  );
  let mut cursor = std::io::Cursor::new(b"  DELETE\n".to_vec());
  assert_eq!(
    super::prompt_teardown_confirmation_from(&InstanceName::parse("alpha")?, &mut cursor)?,
    "DELETE"
  );
  assert_err_contains(
    super::handle_terminal_result(ServerMessage::Event {
      v: PROTOCOL_VERSION,
      stage: "test".to_owned(),
      message: "msg".to_owned(),
    }),
    "Unexpected non-terminal response",
  );
  let borrowed = super::BorrowedEnv(&AppRootEnv);
  assert_eq!(borrowed.effective_uid().await?, 0);
  assert!(borrowed.os_release().await?.is_supported());
  assert_eq!(borrowed.now_unix(), 100);
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn dispatch_covers_missing_config_access_and_stream_error_paths() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("bin").join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("alpha")?, 4300, vec![]);
  cfg.home_dir = paths.home_base.join("alpha");
  cfg.app_dir = cfg.home_dir.join("botge");
  cfg.lock_path = dir.path().join("alpha.lock");
  cfg.save_atomic(&config_path_for(&paths.config_dir, &cfg.name))?;
  let runner = MockRunner::default();
  let fetcher = AppMockFetcher::default();
  for (argv, needle) in [
    (
      vec![
        "botge-control",
        "--instance",
        "missing",
        "stack",
        "enable",
        "activity",
      ],
      "Failed to read instance config",
    ),
    (
      vec![
        "botge-control",
        "--instance",
        "missing",
        "stack",
        "disable",
        "activity",
      ],
      "Failed to read instance config",
    ),
    (
      vec!["botge-control", "--instance", "missing", "stack", "sync"],
      "Failed to read instance config",
    ),
    (
      vec!["botge-control", "--instance", "missing", "stack", "list"],
      "Failed to read instance config",
    ),
    (
      vec!["botge-control", "--instance", "missing", "access", "list"],
      "Failed to read instance config",
    ),
    (
      vec![
        "botge-control",
        "--instance",
        "alpha",
        "restore",
        "/nonexistent-backup",
      ],
      "Missing backup database",
    ),
    (
      vec![
        "botge-control",
        "self-update",
        "--version",
        "v9.9.9-missing",
      ],
      "Missing URL",
    ),
  ] {
    let cli = Cli::try_parse_from(argv)?;
    assert_err_contains(
      dispatch(&cli, &paths, &runner, &AppRootEnv, &fetcher).await,
      needle,
    );
  }
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn dispatch_covers_socket_parse_and_remaining_instance_errors() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("bin").join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("alpha")?, 4300, vec![]);
  cfg.home_dir = paths.home_base.join("alpha");
  cfg.app_dir = cfg.home_dir.join("botge");
  cfg.lock_path = dir.path().join("alpha.lock");
  cfg.save_atomic(&config_path_for(&paths.config_dir, &cfg.name))?;
  let runner = MockRunner::default();
  let fetcher = AppMockFetcher::default();

  for access_argv in [
    vec![
      "botge-control",
      "--instance",
      "alpha",
      "access",
      "grant",
      "alice",
    ],
    vec![
      "botge-control",
      "--instance",
      "alpha",
      "access",
      "revoke",
      "alice",
    ],
    vec!["botge-control", "--instance", "alpha", "access", "list"],
  ] {
    runner.push_err_code(1, "group error");
    let cli = Cli::try_parse_from(access_argv)?;
    assert_err_contains(
      dispatch(&cli, &paths, &runner, &AppRootEnv, &fetcher).await,
      "group error",
    );
  }
  let bad_deploy = Cli::try_parse_from(["botge-control", "deploy", "botge", "bad-digest"])?;
  assert_err_contains(build_socket_operation(&bad_deploy.command), "sha256:");
  let (client_bad, _server_bad) = duplex(64);
  assert_err_contains(
    run_socket_on_stream(client_bad, &bad_deploy).await,
    "sha256:",
  );
  let bad_rollback = Cli::try_parse_from(["botge-control", "rollback", "botge", "--to", "bad"])?;
  assert_err_contains(build_socket_operation(&bad_rollback.command), "sha256:");
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn dispatch_covers_remaining_instance_and_io_error_branches() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("bin").join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("alpha")?, 4300, vec![]);
  cfg.home_dir = paths.home_base.join("alpha");
  cfg.app_dir = cfg.home_dir.join("botge");
  cfg.lock_path = dir.path().join("alpha.lock");
  cfg.save_atomic(&config_path_for(&paths.config_dir, &cfg.name))?;
  let runner = MockRunner::default();
  let fetcher = AppMockFetcher::default();

  // Cover remaining ? / error branches in app.rs:
  // - serve_on_stream missing instance
  let (s_client, _s_server) = duplex(64);
  assert_err_contains(
    serve_on_stream("missing", &paths, &runner, &AppRootEnv, s_client).await,
    "Failed to read instance config",
  );
  // - dispatch Setup failure, missing instance on Teardown/Backup/Restore/ImportData/Inspect, bad instance on Stack
  runner.push_err_code(1, "apt err");
  for (argv, needle) in [
    (vec!["botge-control", "setup", "beta"], "apt err"),
    (
      vec!["botge-control", "teardown", "missing", "--yes", "DELETE"],
      "Failed to read instance config",
    ),
    (
      vec!["botge-control", "--instance", "missing", "backup", "/tmp/b"],
      "Failed to read instance config",
    ),
    (
      vec![
        "botge-control",
        "--instance",
        "missing",
        "restore",
        "/tmp/b",
      ],
      "Failed to read instance config",
    ),
    (
      vec![
        "botge-control",
        "--instance",
        "missing",
        "import-data",
        "/tmp/b",
      ],
      "Failed to read instance config",
    ),
    (
      vec!["botge-control", "--instance", "missing", "inspect"],
      "Failed to read instance config",
    ),
    (
      vec!["botge-control", "--instance", "bad!name", "stack", "list"],
      "Instance name ",
    ),
  ] {
    let cli = Cli::try_parse_from(argv)?;
    assert_err_contains(
      dispatch(&cli, &paths, &runner, &AppRootEnv, &fetcher).await,
      needle,
    );
  }
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn dispatch_covers_sync_admin_socket_and_prompt_io_errors() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("bin").join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("alpha")?, 4300, vec![]);
  cfg.home_dir = paths.home_base.join("alpha");
  cfg.app_dir = cfg.home_dir.join("botge");
  cfg.lock_path = dir.path().join("alpha.lock");
  cfg.save_atomic(&config_path_for(&paths.config_dir, &cfg.name))?;
  let runner = MockRunner::default();
  let fetcher = AppMockFetcher::default();
  // - StackCommand::Sync failure when app_dir is a file
  let sync_cfg_path = config_path_for(&paths.config_dir, &InstanceName::parse("alpha")?);
  let mut sync_cfg = InstanceConfig::load(&sync_cfg_path)?;
  let file_app = dir.path().join("file_app");
  fs::write(&file_app, b"x")?;
  sync_cfg.app_dir = file_app;
  sync_cfg.save_atomic(&sync_cfg_path)?;
  assert_err_contains(
    dispatch(
      &Cli::try_parse_from(["botge-control", "--instance", "alpha", "stack", "sync"])?,
      &paths,
      &runner,
      &AppRootEnv,
      &fetcher,
    )
    .await,
    "File exists",
  );
  // - run_admin_command unreachable non-admin arm, resolve_socket_path_with bad instance,
  //   run_socket_on_stream I/O error, and prompt_teardown_confirmation_from I/O error.
  let status_cli = Cli::try_parse_from(["botge-control", "--instance", "bad!name", "status"])?;
  assert_err_contains(
    super::run_admin_command(&status_cli, &paths, &runner, &AppRootEnv, &fetcher).await,
    "non-admin command",
  );
  assert_err_contains(
    super::resolve_socket_path_with(&status_cli, None),
    "Instance name ",
  );
  let (closed_sock, server_drop) = duplex(64);
  drop(server_drop);
  assert_err_contains(run_socket_on_stream(closed_sock, &status_cli).await, "pipe");
  assert_err_contains(
    super::prompt_teardown_confirmation_from(&InstanceName::parse("alpha")?, &mut FailingBufRead),
    "stdin failed",
  );
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn stack_disable_keeps_the_stack_when_its_containers_cannot_be_stopped() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![Stack::Quantum]);
  cfg.home_dir = paths.home_base.join("botge");
  cfg.app_dir = cfg.home_dir.join("botge");
  cfg.lock_path = dir.path().join("botge.lock");
  let cfg_path = config_path_for(&paths.config_dir, &cfg.name);
  cfg.save_atomic(&cfg_path)?;

  let runner = MockRunner::default();
  runner.push_ok(""); // chown -h lock
  runner.push_err_code(1, "daemon down");
  assert_err_contains(
    dispatch(
      &Cli::try_parse_from(["botge-control", "stack", "disable", "quantum"])?,
      &paths,
      &runner,
      &AppRootEnv,
      &AppMockFetcher::default(),
    )
    .await,
    "stop the quantum containers",
  );
  runner.assert_drained();
  assert_eq!(
    InstanceConfig::load(&cfg_path)?.stacks,
    vec![Stack::Quantum]
  );

  // Enabling or disabling a stack waits for no one: a held control lock refuses both.
  let held = ControlLock::try_acquire(&cfg.lock_path, LockMode::Exclusive)?;
  for action in ["enable", "disable"] {
    let error = dispatch(
      &Cli::try_parse_from(["botge-control", "stack", action, "chemistry"])?,
      &paths,
      &runner,
      &AppRootEnv,
      &AppMockFetcher::default(),
    )
    .await
    .err()
    .map(|error| error.to_string());
    assert_eq!(
      error.as_deref(),
      Some("Another control operation is active.")
    );
  }
  drop(held);
  assert_eq!(
    InstanceConfig::load(&cfg_path)?.stacks,
    vec![Stack::Quantum]
  );
  Ok(())
}

#[tokio::test]
async fn stack_enable_reports_lock_ownership_and_sync_failures() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.home_dir = paths.home_base.join("botge");
  cfg.app_dir = cfg.home_dir.join("botge");
  let cfg_path = config_path_for(&paths.config_dir, &cfg.name);
  let enable = || Cli::try_parse_from(["botge-control", "stack", "enable", "quantum"]);
  let runner = MockRunner::default();
  let fetcher = AppMockFetcher::default();

  // A lock path under a file cannot be opened.
  let blocker = dir.path().join("blocker");
  fs::write(&blocker, "")?;
  cfg.lock_path = blocker.join("botge.lock");
  cfg.save_atomic(&cfg_path)?;
  assert_err_contains(
    dispatch(&enable()?, &paths, &runner, &AppRootEnv, &fetcher).await,
    "lock directory",
  );

  // The lock's ownership cannot be set.
  cfg.lock_path = dir.path().join("botge.lock");
  cfg.save_atomic(&cfg_path)?;
  runner.push_err_code(1, "chown failed");
  assert_err_contains(
    dispatch(&enable()?, &paths, &runner, &AppRootEnv, &fetcher).await,
    "chown failed",
  );

  // The app files cannot be set up, or their ownership cannot be set.
  fs::create_dir_all(&cfg.home_dir)?;
  fs::write(&cfg.app_dir, "")?;
  runner.push_ok(""); // chown -h lock
  assert_err_contains(
    dispatch(&enable()?, &paths, &runner, &AppRootEnv, &fetcher).await,
    "File exists",
  );
  fs::remove_file(&cfg.app_dir)?;
  runner.push_ok(""); // chown -h lock
  runner.push_err_code(1, "chown -R failed");
  assert_err_contains(
    dispatch(&enable()?, &paths, &runner, &AppRootEnv, &fetcher).await,
    "chown -R failed",
  );
  runner.assert_drained();
  Ok(())
}
