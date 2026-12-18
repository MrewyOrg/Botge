//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use anyhow::Result;
use tempfile::tempdir;

use super::{docker_sources_content, gh_sources_content, run_setup};
use crate::{
  InstanceName, Stack,
  admin::HostPaths,
  compose::tests::{MockEnv, MockRunner, assert_err_contains},
  runner::{OsRelease, SysEnv},
};

/// Mock root environment with configurable OS release.
#[derive(Debug, Clone)]
struct RootOsEnv {
  /// OS release returned to setup.
  os: OsRelease,
}

impl SysEnv for RootOsEnv {
  fn effective_uid(&self) -> impl Future<Output = Result<u32>> + Send {
    std::future::ready(Ok(0))
  }

  fn os_release(&self) -> impl Future<Output = Result<OsRelease>> + Send {
    std::future::ready(Ok(self.os.clone()))
  }

  fn now_unix(&self) -> u64 {
    0
  }
}

fn queue_setup_happy_path(runner: &MockRunner, rootless_output: &str) {
  runner.push_ok(""); // apt-get update
  runner.push_ok(""); // apt-get install prereqs
  runner.push_ok(""); // apt-get remove conflicting
  runner.push_ok("amd64\n"); // dpkg --print-architecture
  runner.push_ok(""); // curl docker.asc
  runner.push_ok(""); // curl gh gpg
  runner.push_ok(""); // apt-get update
  runner.push_ok(""); // apt-get install docker + gh
  runner.push_ok(""); // systemctl disable docker
  runner.push_err_code(2, ""); // id -u (new user)
  runner.push_ok(""); // getent passwd 4242 (taken -> try 4243)
  runner.push_err_code(2, ""); // getent passwd 4243 (free)
  runner.push_ok(""); // getent group (exists)
  runner.push_err_code(1, ""); // id -u (create)
  runner.push_ok(""); // useradd
  runner.push_err_code(2, ""); // getent trigger group
  runner.push_ok(""); // groupadd trigger
  runner.push_ok(""); // enable-linger
  runner.push_ok(""); // systemctl start user@
  runner.push_err_code(3, "inactive"); // is-active docker.service
  runner.push_ok(""); // systemd-run dockerd-rootless-setuptool.sh
  runner.push_ok(""); // user daemon-reload
  runner.push_ok(""); // user enable docker.service
  runner.push_ok(rootless_output); // docker info
  runner.push_ok("Docker Compose v2\n"); // docker compose version
  runner.push_ok(""); // chown -R
  runner.push_ok(""); // systemd-analyze verify
  runner.push_ok(""); // daemon-reload
  runner.push_ok(""); // enable socket
  runner.push_ok(""); // restart socket
}

#[tokio::test]
async fn setup_provisions_supported_os_and_rejects_invalid_hosts() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let name = InstanceName::parse("botge")?;

  // Non-root rejected.
  let runner = MockRunner::default();
  assert_err_contains(
    run_setup(&runner, &MockEnv { now: 0 }, &paths, &name, None, vec![]).await,
    "root",
  );

  // Unsupported OS rejected.
  let alpine_env = RootOsEnv {
    os: OsRelease {
      id: "alpine".to_owned(),
      version_id: "3.20".to_owned(),
      version_codename: "edge".to_owned(),
    },
  };
  assert_err_contains(
    run_setup(&runner, &alpine_env, &paths, &name, None, vec![]).await,
    "Unsupported",
  );

  // Ubuntu 24.04 happy path.
  let ubuntu_env = RootOsEnv {
    os: OsRelease {
      id: "ubuntu".to_owned(),
      version_id: "24.04".to_owned(),
      version_codename: "noble".to_owned(),
    },
  };
  assert!(docker_sources_content(&ubuntu_env.os, "arm64").contains("ubuntu"));
  assert!(gh_sources_content("arm64").contains("arm64"));

  queue_setup_happy_path(&runner, "[\"rootless\"]\n");
  let created = run_setup(
    &runner,
    &ubuntu_env,
    &paths,
    &name,
    None,
    vec![Stack::Activity],
  )
  .await?;
  assert_eq!(created.uid, 4243);
  assert!(paths.config_dir.join("botge.toml").is_file());
  assert!(
    paths
      .systemd_dir
      .join("botge-control-botge.socket")
      .is_file()
  );
  assert!(created.app_dir.join("compose.activity.yaml").is_file());
  runner.assert_drained();

  // Non-rootless Docker rejected on an existing UID.
  let runner2 = MockRunner::default();
  runner2.push_ok(""); // apt update
  runner2.push_ok(""); // apt install
  runner2.push_ok(""); // apt remove
  runner2.push_ok("arm64\n"); // dpkg
  runner2.push_ok(""); // curl docker
  runner2.push_ok(""); // curl gh
  runner2.push_ok(""); // apt update
  runner2.push_ok(""); // apt install
  runner2.push_ok(""); // systemctl disable
  runner2.push_ok("2005\n"); // id -u (existing user)
  runner2.push_ok(""); // getent group
  runner2.push_ok("2005\n"); // id -u (already exists)
  runner2.push_ok(""); // getent trigger
  runner2.push_ok(""); // enable-linger
  runner2.push_ok(""); // start user@
  runner2.push_err_code(3, "inactive"); // is-active docker.service
  runner2.push_ok(""); // systemd-run
  runner2.push_ok(""); // daemon-reload
  runner2.push_ok(""); // enable docker
  runner2.push_ok("[\"cgroup2\"]\n"); // NOT rootless
  assert_err_contains(
    run_setup(&runner2, &ubuntu_env, &paths, &name, Some(2005), vec![]).await,
    "rootless",
  );
  runner2.assert_drained();

  // Existing UID mismatch rejected.
  let runner3 = MockRunner::default();
  runner3.push_ok(""); // apt update
  runner3.push_ok(""); // apt install
  runner3.push_ok(""); // apt remove
  runner3.push_ok("amd64\n"); // dpkg
  runner3.push_ok(""); // curl docker
  runner3.push_ok(""); // curl gh
  runner3.push_ok(""); // apt update
  runner3.push_ok(""); // apt install
  runner3.push_ok(""); // systemctl disable
  runner3.push_ok("9999\n"); // existing UID != 2005
  assert_err_contains(
    run_setup(&runner3, &ubuntu_env, &paths, &name, Some(2005), vec![]).await,
    "UID",
  );
  runner3.assert_drained();
  Ok(())
}

#[tokio::test]
async fn setup_helpers_cover_uid_allocation_and_error_paths() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("bin").join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let name = InstanceName::parse("botge")?;
  let mut created = crate::config::InstanceConfig::for_new(name.clone(), 4242, vec![]);
  created.home_dir = paths.home_base.join("botge");
  created.app_dir = created.home_dir.join("botge");
  created.save_atomic(&paths.config_dir.join("botge.toml"))?;
  let ubuntu_env = RootOsEnv {
    os: OsRelease {
      id: "ubuntu".to_owned(),
      version_id: "24.04".to_owned(),
      version_codename: "noble".to_owned(),
    },
  };

  // Early apt failure surfaces error.
  let runner4 = MockRunner::default();
  runner4.push_err_code(1, "apt failed");
  assert_err_contains(
    run_setup(&runner4, &ubuntu_env, &paths, &name, None, vec![]).await,
    "apt failed",
  );
  runner4.assert_drained();

  // resolve_uid with explicit_uid=None handles existing user and taken candidate UIDs.
  let uid_runner = MockRunner::default();
  uid_runner.push_ok("4242\n");
  assert_eq!(super::resolve_uid(&uid_runner, &name, None).await?, 4242);

  uid_runner.push_err_code(1, "no user"); // id -u
  uid_runner.push_ok("taken\n"); // getent passwd 4242 -> taken
  uid_runner.push_err_code(2, "free"); // getent passwd 4243 -> free
  assert_eq!(super::resolve_uid(&uid_runner, &name, None).await?, 4243);
  uid_runner.assert_drained();

  // provision_account_and_rootless when user/group/trigger already exist, plus failure paths.
  let acct_runner = MockRunner::default();
  acct_runner.push_ok(""); // getent group
  acct_runner.push_ok("4242\n"); // id -u (user exists)
  acct_runner.push_ok(""); // getent trigger (group exists)
  acct_runner.push_ok(""); // loginctl enable-linger
  acct_runner.push_ok(""); // systemctl start user@
  acct_runner.push_ok(""); // is-active docker.service (already active -> skip install)
  acct_runner.push_ok("[\"rootless\"]\n"); // docker info
  acct_runner.push_ok(""); // docker compose version
  super::provision_account_and_rootless(&acct_runner, &created).await?;

  acct_runner.push_err_code(1, "dpkg err");
  assert_err_contains(
    super::configure_apt_repos(&acct_runner, &paths, &ubuntu_env.os_release().await?).await,
    "dpkg err",
  );
  std::fs::create_dir_all(&created.app_dir)?;
  acct_runner.push_err_code(1, "chown err");
  assert_err_contains(
    super::set_app_ownership(&acct_runner, &created).await,
    "chown err",
  );
  acct_runner.push_err_code(1, "verify err");
  assert_err_contains(
    super::install_systemd_units(&acct_runner, &paths, &created).await,
    "verify err",
  );

  // Directory creation failures in configure_apt_repos and install_systemd_units.
  let bad_paths = HostPaths {
    apt_keyrings_dir: paths.config_dir.join("botge.toml"), // existing file
    systemd_dir: paths.config_dir.join("botge.toml"),      // existing file
    ..paths.clone()
  };
  acct_runner.push_ok("amd64\n");
  assert_err_contains(
    super::configure_apt_repos(&acct_runner, &bad_paths, &ubuntu_env.os_release().await?).await,
    "File exists",
  );
  assert_err_contains(
    super::install_systemd_units(&acct_runner, &bad_paths, &created).await,
    "File exists",
  );
  acct_runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn setup_helpers_cover_account_and_docker_verify_errors() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("bin").join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let name = InstanceName::parse("botge")?;
  let mut created = crate::config::InstanceConfig::for_new(name.clone(), 4242, vec![]);
  created.home_dir = paths.home_base.join("botge");
  created.app_dir = created.home_dir.join("botge");
  created.save_atomic(&paths.config_dir.join("botge.toml"))?;
  let acct_runner = MockRunner::default();

  // groupadd / useradd failures in provision_account_and_rootless.
  acct_runner.push_err_code(2, "no group");
  acct_runner.push_err_code(1, "groupadd fail");
  assert_err_contains(
    super::provision_account_and_rootless(&acct_runner, &created).await,
    "groupadd fail",
  );
  acct_runner.push_ok(""); // group exists
  acct_runner.push_err_code(1, "no user");
  acct_runner.push_err_code(1, "useradd fail");
  assert_err_contains(
    super::provision_account_and_rootless(&acct_runner, &created).await,
    "useradd fail",
  );

  // resolve_uid non-numeric / spawn errors, provision_account_and_rootless spawn/trigger errors,
  // verify_rootless_docker errors, and apt_sources_dir failure.
  acct_runner.push_ok("not-a-uid\n");
  assert_err_contains(super::resolve_uid(&acct_runner, &name, None).await, "digit");
  acct_runner.push_spawn_err("id spawn");
  assert_err_contains(
    super::resolve_uid(&acct_runner, &name, None).await,
    "id spawn",
  );
  acct_runner.push_err_code(1, "no user");
  acct_runner.push_spawn_err("getent spawn");
  assert_err_contains(
    super::resolve_uid(&acct_runner, &name, None).await,
    "getent spawn",
  );

  acct_runner.push_spawn_err("getent group spawn");
  assert_err_contains(
    super::provision_account_and_rootless(&acct_runner, &created).await,
    "getent group spawn",
  );
  acct_runner.push_ok(""); // group exists
  acct_runner.push_spawn_err("id spawn");
  assert_err_contains(
    super::provision_account_and_rootless(&acct_runner, &created).await,
    "id spawn",
  );
  acct_runner.push_ok(""); // group exists
  acct_runner.push_ok("4242\n"); // user exists
  acct_runner.push_spawn_err("getent trigger spawn");
  assert_err_contains(
    super::provision_account_and_rootless(&acct_runner, &created).await,
    "getent trigger spawn",
  );
  acct_runner.push_ok(""); // group exists
  acct_runner.push_ok("4242\n"); // user exists
  acct_runner.push_err_code(2, "no trigger");
  acct_runner.push_err_code(1, "groupadd trigger fail");
  assert_err_contains(
    super::provision_account_and_rootless(&acct_runner, &created).await,
    "groupadd trigger fail",
  );
  acct_runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn setup_helpers_cover_docker_verify_and_apt_repo_errors() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("bin").join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let name = InstanceName::parse("botge")?;
  let mut created = crate::config::InstanceConfig::for_new(name, 4242, vec![]);
  created.home_dir = paths.home_base.join("botge");
  created.app_dir = created.home_dir.join("botge");
  let ubuntu_env = RootOsEnv {
    os: OsRelease {
      id: "ubuntu".to_owned(),
      version_id: "24.04".to_owned(),
      version_codename: "noble".to_owned(),
    },
  };
  let acct_runner = MockRunner::default();

  acct_runner.push_err_code(1, "docker info err");
  assert_err_contains(
    super::verify_rootless_docker(&acct_runner, &created).await,
    "docker info err",
  );
  acct_runner.push_ok("[\"rootless\"]\n");
  acct_runner.push_err_code(1, "compose version err");
  assert_err_contains(
    super::verify_rootless_docker(&acct_runner, &created).await,
    "compose version err",
  );

  std::fs::create_dir_all(&paths.config_dir)?;
  std::fs::write(paths.config_dir.join("botge.toml"), b"file")?;
  let bad_sources = HostPaths {
    apt_sources_dir: paths.config_dir.join("botge.toml"),
    ..paths.clone()
  };
  acct_runner.push_ok("amd64\n");
  assert_err_contains(
    super::configure_apt_repos(&acct_runner, &bad_sources, &ubuntu_env.os_release().await?).await,
    "File exists",
  );

  // Existing GPG keyring file gets 0644 permissions enforced.
  std::fs::create_dir_all(&paths.apt_keyrings_dir)?;
  std::fs::write(paths.apt_keyrings_dir.join("docker.asc"), b"key")?;
  acct_runner.push_ok("amd64\n");
  acct_runner.push_ok(""); // curl docker
  acct_runner.push_ok(""); // curl gh
  super::configure_apt_repos(&acct_runner, &paths, &ubuntu_env.os_release().await?).await?;
  acct_runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn setup_helpers_cover_docker_active_and_os_errors() -> Result<()> {
  struct ErrOsEnv;
  impl SysEnv for ErrOsEnv {
    fn effective_uid(&self) -> impl Future<Output = Result<u32>> + Send {
      std::future::ready(Ok(0))
    }
    fn os_release(&self) -> impl Future<Output = Result<OsRelease>> + Send {
      std::future::ready(Err(anyhow::anyhow!("os release fail")))
    }
    fn now_unix(&self) -> u64 {
      0
    }
  }

  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("bin").join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let name = InstanceName::parse("botge")?;
  let mut created = crate::config::InstanceConfig::for_new(name.clone(), 4242, vec![]);
  created.home_dir = paths.home_base.join("botge");
  created.app_dir = created.home_dir.join("botge");
  let acct_runner = MockRunner::default();

  // provision_account_and_rootless skips rootless install when docker.service is already active.
  acct_runner.push_ok(""); // group exists
  acct_runner.push_ok("4242\n"); // user exists
  acct_runner.push_ok(""); // trigger group exists
  acct_runner.push_ok(""); // loginctl enable-linger
  acct_runner.push_ok(""); // systemctl start user@uid.service
  acct_runner.push_ok(""); // systemctl is-active --quiet docker.service
  acct_runner.push_ok("[\"rootless\"]\n"); // docker info
  acct_runner.push_ok("v2.29.0\n"); // docker compose version
  super::provision_account_and_rootless(&acct_runner, &created).await?;

  // loginctl, is-active spawn, and systemd-run errors in provision_account_and_rootless.
  acct_runner.push_ok(""); // group exists
  acct_runner.push_ok("4242\n"); // user exists
  acct_runner.push_ok(""); // trigger group exists
  acct_runner.push_err_code(1, "linger fail");
  assert_err_contains(
    super::provision_account_and_rootless(&acct_runner, &created).await,
    "linger fail",
  );

  acct_runner.push_ok(""); // group exists
  acct_runner.push_ok("4242\n"); // user exists
  acct_runner.push_ok(""); // trigger group exists
  acct_runner.push_ok(""); // enable-linger
  acct_runner.push_ok(""); // systemctl start
  acct_runner.push_spawn_err("is-active spawn");
  assert_err_contains(
    super::provision_account_and_rootless(&acct_runner, &created).await,
    "is-active spawn",
  );

  acct_runner.push_ok(""); // group exists
  acct_runner.push_ok("4242\n"); // user exists
  acct_runner.push_ok(""); // trigger group exists
  acct_runner.push_ok(""); // enable-linger
  acct_runner.push_ok(""); // systemctl start
  acct_runner.push_err_code(3, "inactive");
  acct_runner.push_err_code(1, "systemd-run fail");
  assert_err_contains(
    super::provision_account_and_rootless(&acct_runner, &created).await,
    "systemd-run fail",
  );

  // set_app_ownership failure and env.os_release() error in run_setup.
  std::fs::create_dir_all(&created.app_dir)?;
  acct_runner.push_err_code(1, "chown app fail");
  assert_err_contains(
    super::set_app_ownership(&acct_runner, &created).await,
    "chown app fail",
  );
  assert_err_contains(
    run_setup(&acct_runner, &ErrOsEnv, &paths, &name, None, vec![]).await,
    "os release fail",
  );

  // home_base as an existing regular file fails fs::create_dir_all in provision_account_and_rootless.
  let file_home_base = dir.path().join("file_home_base");
  std::fs::write(&file_home_base, b"not-a-dir")?;
  let mut bad_base_cfg = created.clone();
  bad_base_cfg.home_dir = file_home_base.join("botge");
  acct_runner.push_ok(""); // group exists
  acct_runner.push_err_code(1, "no user");
  assert_err_contains(
    super::provision_account_and_rootless(&acct_runner, &bad_base_cfg).await,
    "File exists",
  );
  acct_runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn set_app_ownership_skips_nginx_cache_and_symlinks() -> Result<()> {
  let dir = tempdir()?;
  let outside = dir.path().join("outside");
  std::fs::create_dir_all(&outside)?;
  let outside_file = outside.join("outside.txt");
  std::fs::write(&outside_file, b"external")?;

  let mut cfg = crate::config::InstanceConfig::for_new(InstanceName::parse("botge")?, 4242, vec![]);
  cfg.home_dir = dir.path().join("var").join("botge");
  cfg.app_dir = cfg.home_dir.join("botge");

  let runner = MockRunner::default();
  assert_err_contains(
    super::set_app_ownership(&runner, &cfg).await,
    "No such file",
  );
  assert_eq!(runner.recorded(), []);

  let nginx_dir = cfg.app_dir.join("nginx");
  let cache_entry = nginx_dir
    .join("cache")
    .join("2")
    .join("ab")
    .join("cached-emote");
  let extra_dir = cfg.app_dir.join("extra");
  std::fs::create_dir_all(cache_entry.parent().unwrap_or(&nginx_dir))?;
  std::fs::create_dir_all(&extra_dir)?;

  let compose_file = cfg.app_dir.join("compose.yaml");
  let env_file = cfg.app_dir.join(".env");
  let override_file = cfg.app_dir.join("compose.override.yaml");
  let nginx_conf = nginx_dir.join("botge-nginx.conf");
  let nested_file = extra_dir.join("nested.txt");
  let link_dir = extra_dir.join("link-dir");

  std::fs::write(&compose_file, b"services: {}\n")?;
  std::fs::write(&env_file, b"TOKEN=x\n")?;
  std::fs::write(&override_file, b"services: {}\n")?;
  std::fs::write(&nginx_conf, b"server {}\n")?;
  std::fs::write(&cache_entry, b"cached")?;
  std::fs::write(&nested_file, b"nested")?;
  std::os::unix::fs::symlink(&outside, &link_dir)?;

  runner.push_ok("");
  super::set_app_ownership(&runner, &cfg).await?;
  runner.assert_drained();

  let calls = runner.recorded();
  let [call] = calls.as_slice() else {
    anyhow::bail!("expected one chown call, got {calls:?}");
  };
  assert_eq!(call.program, "chown");
  assert_eq!(
    call.args.get(..3),
    Some(["-h", "botge:botge", "--"].map(str::to_owned).as_slice())
  );

  let paths = call.args.get(3..).unwrap_or_default();
  for expected in [
    &cfg.app_dir,
    &compose_file,
    &env_file,
    &override_file,
    &nginx_dir,
    &nginx_conf,
    &extra_dir,
    &nested_file,
    &link_dir,
  ] {
    let expected_str = expected.display().to_string();
    assert!(
      paths.contains(&expected_str),
      "expected chown targets to include {expected_str}, got {paths:?}"
    );
  }
  let cache_prefix = nginx_dir.join("cache").display().to_string();
  assert!(
    !paths
      .iter()
      .any(|path| path == &cache_prefix || path.starts_with(&format!("{cache_prefix}/"))),
    "expected chown targets to skip nginx/cache, got {paths:?}"
  );
  let outside_str = outside_file.display().to_string();
  assert!(
    !paths.contains(&outside_str),
    "expected chown targets not to traverse symlinks, got {paths:?}"
  );
  Ok(())
}
