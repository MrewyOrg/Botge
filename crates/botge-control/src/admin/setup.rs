//! Host provisioning (`setup`) for Debian 12/13 and Ubuntu 24.04 with rootless Docker.

use std::{
  fs,
  os::unix::fs::PermissionsExt as _,
  path::{Path, PathBuf},
};

use anyhow::{Context as _, Result, ensure};

use crate::{
  InstanceName, Stack,
  admin::{HostPaths, config_path_for, ensure_root, rootless_env, stack::sync_stack_files},
  config::InstanceConfig,
  runner::{CommandRunner, CommandSpec, OsRelease, SysEnv, run_all_checked, run_checked},
  templates,
};

/// Default starting UID when allocating a dynamic control account UID.
const DEFAULT_START_UID: u32 = 4242;

/// Conflicting distro Docker packages removed before installing Docker CE.
const CONFLICTING_PACKAGES: [&str; 7] = [
  "docker.io",
  "docker-compose",
  "docker-doc",
  "docker-buildx",
  "podman-docker",
  "containerd",
  "runc",
];

/// Renders the deb822 Docker APT repository source file for `os` and `arch`.
#[must_use]
pub fn docker_sources_content(os: &OsRelease, arch: &str) -> String {
  let id = &os.id;
  let codename = &os.version_codename;
  format!(
    "Types: deb\n\
     URIs: https://download.docker.com/linux/{id}\n\
     Suites: {codename}\n\
     Components: stable\n\
     Architectures: {arch}\n\
     Signed-By: /etc/apt/keyrings/docker.asc\n"
  )
}

/// Renders the deb822 GitHub CLI (`gh`) APT repository source file for `arch`.
#[must_use]
pub fn gh_sources_content(arch: &str) -> String {
  format!(
    "Types: deb\n\
     URIs: https://cli.github.com/packages\n\
     Suites: stable\n\
     Components: main\n\
     Architectures: {arch}\n\
     Signed-By: /etc/apt/keyrings/githubcli-archive-keyring.gpg\n"
  )
}

/// Provisions a host instance with rootless Docker, embedded Compose files, and systemd units.
///
/// # Errors
///
/// Returns an error if not run as root, on unsupported OSes, or if any provisioning command fails.
pub async fn run_setup(
  runner: &impl CommandRunner,
  env: &impl SysEnv,
  paths: &HostPaths,
  name: &InstanceName,
  explicit_uid: Option<u32>,
  stacks: Vec<Stack>,
) -> Result<InstanceConfig> {
  ensure_root(env).await?;
  let os = env.os_release().await?;
  ensure!(
    os.is_supported(),
    "Unsupported OS: {} {} (supported: Debian 12/13, Ubuntu 24.04).",
    os.id,
    os.version_id
  );

  install_docker_and_gh(runner, paths, &os).await?;
  let uid = resolve_uid(runner, name, explicit_uid).await?;
  let mut config = InstanceConfig::for_new(name.clone(), uid, stacks);
  config.home_dir = paths.home_base.join(name.as_str());
  config.app_dir = config.home_dir.join("botge");
  config.validate()?;

  provision_account_and_rootless(runner, &config).await?;
  config.save_atomic(&config_path_for(&paths.config_dir, name))?;
  sync_stack_files(&config)?;
  set_app_ownership(runner, &config).await?;
  install_systemd_units(runner, paths, &config).await?;
  Ok(config)
}

/// Installs Docker CE, rootless extras, and GitHub CLI (`gh`) via APT.
///
/// # Errors
///
/// Returns an error if any `apt-get`, `dpkg`, or key fetch command fails.
async fn install_docker_and_gh(
  runner: &impl CommandRunner,
  paths: &HostPaths,
  os: &OsRelease,
) -> Result<()> {
  run_all_checked(
    runner,
    &[
      CommandSpec::new("apt-get")
        .args(["update"])
        .env("DEBIAN_FRONTEND", "noninteractive"),
      CommandSpec::new("apt-get")
        .args([
          "install",
          "-y",
          "--no-upgrade",
          "ca-certificates",
          "curl",
          "dbus-user-session",
          "gnupg",
          "systemd-container",
          "uidmap",
        ])
        .env("DEBIAN_FRONTEND", "noninteractive"),
    ],
  )
  .await?;

  let mut remove_args = vec!["remove", "-y", "--ignore-missing"];
  remove_args.extend(CONFLICTING_PACKAGES);
  let _remove_out = runner
    .run(
      &CommandSpec::new("apt-get")
        .args(remove_args)
        .env("DEBIAN_FRONTEND", "noninteractive"),
    )
    .await?;

  configure_apt_repos(runner, paths, os).await?;

  run_all_checked(
    runner,
    &[
      CommandSpec::new("apt-get")
        .args(["update"])
        .env("DEBIAN_FRONTEND", "noninteractive"),
      CommandSpec::new("apt-get")
        .args([
          "install",
          "-y",
          "docker-ce",
          "docker-ce-cli",
          "containerd.io",
          "docker-compose-plugin",
          "docker-ce-rootless-extras",
          "gh",
        ])
        .env("DEBIAN_FRONTEND", "noninteractive"),
      CommandSpec::new("systemctl").args(["disable", "--now", "docker.service", "docker.socket"]),
    ],
  )
  .await?;
  Ok(())
}

/// Fetches signing keys and writes deb822 APT source files for Docker and GitHub CLI.
///
/// # Errors
///
/// Returns an error if `dpkg`, `curl`, or writing source files fails.
async fn configure_apt_repos(
  runner: &impl CommandRunner,
  paths: &HostPaths,
  os: &OsRelease,
) -> Result<()> {
  let arch_out = run_checked(
    runner,
    &CommandSpec::new("dpkg").args(["--print-architecture"]),
  )
  .await?;
  let arch = arch_out.stdout.trim();

  fs::create_dir_all(&paths.apt_keyrings_dir)?;
  fs::create_dir_all(&paths.apt_sources_dir)?;
  let docker_gpg = paths.apt_keyrings_dir.join("docker.asc");
  let docker_url = format!("https://download.docker.com/linux/{}/gpg", os.id);
  let gh_gpg = paths.apt_keyrings_dir.join("githubcli-archive-keyring.gpg");
  run_all_checked(
    runner,
    &[
      CommandSpec::new("curl").args([
        "-fsSL",
        &docker_url,
        "-o",
        &docker_gpg.display().to_string(),
      ]),
      CommandSpec::new("curl").args([
        "-fsSL",
        "https://cli.github.com/packages/githubcli-archive-keyring.gpg",
        "-o",
        &gh_gpg.display().to_string(),
      ]),
    ],
  )
  .await?;

  for gpg in [&docker_gpg, &gh_gpg] {
    if gpg.exists() {
      fs::set_permissions(gpg, fs::Permissions::from_mode(0o644))?;
    }
  }
  crate::write_atomic(
    &paths.apt_sources_dir.join("docker.sources"),
    docker_sources_content(os, arch).as_bytes(),
    0o644,
  )?;
  crate::write_atomic(
    &paths.apt_sources_dir.join("github-cli.sources"),
    gh_sources_content(arch).as_bytes(),
    0o644,
  )?;
  Ok(())
}

/// Resolves the existing or newly allocated UID for `name`.
///
/// # Errors
///
/// Returns an error if an existing account conflicts or UID lookup fails.
async fn resolve_uid(
  runner: &impl CommandRunner,
  name: &InstanceName,
  explicit_uid: Option<u32>,
) -> Result<u32> {
  let id_out = runner
    .run(&CommandSpec::new("id").args(["-u", name.as_str()]))
    .await?;
  if id_out.is_success() {
    let existing = id_out
      .stdout
      .trim()
      .parse::<u32>()
      .context("Invalid UID from id -u.")?;
    if let Some(wanted) = explicit_uid {
      ensure!(
        existing == wanted,
        "Existing user {name} has UID {existing}, expected {wanted}."
      );
    }
    return Ok(existing);
  }
  if let Some(wanted) = explicit_uid {
    return Ok(wanted);
  }
  let mut candidate = DEFAULT_START_UID;
  loop {
    let check = runner
      .run(&CommandSpec::new("getent").args(["passwd", &candidate.to_string()]))
      .await?;
    if !check.is_success() {
      return Ok(candidate);
    }
    candidate = candidate
      .checked_add(1)
      .context("Exhausted candidate UIDs.")?;
  }
}

/// Creates the control user/group, enables linger, and installs rootless Docker.
///
/// # Errors
///
/// Returns an error if user/group creation or rootless Docker verification fails.
async fn provision_account_and_rootless(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
) -> Result<()> {
  let group_check = runner
    .run(&CommandSpec::new("getent").args(["group", &config.user]))
    .await?;
  if !group_check.is_success() {
    run_checked(runner, &CommandSpec::new("groupadd").args([&config.user])).await?;
  }

  let user_check = runner
    .run(&CommandSpec::new("id").args(["-u", &config.user]))
    .await?;
  if !user_check.is_success() {
    if let Some(home_base) = config.home_dir.parent() {
      fs::create_dir_all(home_base)?;
      fs::set_permissions(home_base, fs::Permissions::from_mode(0o755))?;
    }
    run_checked(
      runner,
      &CommandSpec::new("useradd").args([
        "--uid",
        &config.uid.to_string(),
        "--gid",
        &config.user,
        "--home-dir",
        &config.home_dir.display().to_string(),
        "--create-home",
        "--shell",
        "/bin/bash",
        &config.user,
      ]),
    )
    .await?;
  }

  let trigger_check = runner
    .run(&CommandSpec::new("getent").args(["group", &config.group]))
    .await?;
  if !trigger_check.is_success() {
    run_checked(runner, &CommandSpec::new("groupadd").args([&config.group])).await?;
  }

  let user_svc = format!("user@{}.service", config.uid);
  let machine = format!("{}@.host", config.user);
  let home_env = format!("HOME={}", config.home_dir.display());
  let xdg_env = format!("XDG_RUNTIME_DIR={}", config.runtime_dir.display());
  let bus_env = format!(
    "DBUS_SESSION_BUS_ADDRESS=unix:path={}/bus",
    config.runtime_dir.display()
  );
  run_all_checked(
    runner,
    &[
      CommandSpec::new("loginctl").args(["enable-linger", &config.user]),
      CommandSpec::new("systemctl").args(["start", &user_svc]),
    ],
  )
  .await?;
  let docker_active = runner
    .run(&CommandSpec::new("systemctl").args([
      "--user",
      "--machine",
      &machine,
      "is-active",
      "--quiet",
      "docker.service",
    ]))
    .await?;
  if !docker_active.is_success() {
    run_all_checked(
      runner,
      &[
        CommandSpec::new("systemd-run").args([
          "--user",
          "--machine",
          &machine,
          "--wait",
          "--collect",
          "--pipe",
          "-E",
          &home_env,
          "-E",
          &xdg_env,
          "-E",
          &bus_env,
          "/usr/bin/dockerd-rootless-setuptool.sh",
          "install",
        ]),
        CommandSpec::new("systemctl").args(["--user", "--machine", &machine, "daemon-reload"]),
        CommandSpec::new("systemctl").args([
          "--user",
          "--machine",
          &machine,
          "enable",
          "--now",
          "docker.service",
        ]),
      ],
    )
    .await?;
  }

  verify_rootless_docker(runner, config).await
}

/// Verifies that Docker runs in rootless mode and Docker Compose is available.
///
/// # Errors
///
/// Returns an error if `docker info` omits `rootless` or `docker compose version` fails.
async fn verify_rootless_docker(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
) -> Result<()> {
  let mut info_spec = CommandSpec::new("runuser").args([
    "-u",
    &config.user,
    "--",
    "docker",
    "info",
    "--format",
    "{{json .SecurityOptions}}",
  ]);
  info_spec.env = rootless_env(config);
  let info_out = run_checked(runner, &info_spec).await?;
  ensure!(
    info_out.stdout.contains("rootless"),
    "Docker is not running in rootless mode."
  );

  let mut compose_spec =
    CommandSpec::new("runuser").args(["-u", &config.user, "--", "docker", "compose", "version"]);
  compose_spec.env = rootless_env(config);
  run_checked(runner, &compose_spec).await?;
  Ok(())
}

/// Collects paths under `app_dir` for `chown -h`, skipping `nginx/cache` and symlink targets.
///
/// # Errors
///
/// Returns an error if reading `app_dir` or any non-cache subdirectory fails.
fn collect_ownership_targets(app_dir: &Path) -> Result<Vec<PathBuf>> {
  let nginx_cache = app_dir.join("nginx").join("cache");
  let mut targets = vec![app_dir.to_path_buf()];
  let mut pending = vec![app_dir.to_path_buf()];
  while let Some(dir) = pending.pop() {
    for entry in fs::read_dir(&dir)? {
      let entry = entry?;
      let path = entry.path();
      if path == nginx_cache {
        continue;
      }
      let is_dir = entry.file_type()?.is_dir();
      if is_dir {
        pending.push(path.clone());
      }
      targets.push(path);
    }
  }
  targets.sort();
  Ok(targets)
}

/// Sets ownership of `config.app_dir` to `<user>:<user>`, leaving `nginx/cache` untouched.
///
/// Uses `chown -h` so symlinks are never dereferenced and preserves container-owned cache files
/// under rootless Docker.
///
/// # Errors
///
/// Returns an error if inspecting `config.app_dir` or running `chown` fails.
pub(crate) async fn set_app_ownership(
  runner: &impl CommandRunner,
  config: &InstanceConfig,
) -> Result<()> {
  let owner = format!("{}:{}", config.user, config.user);
  let targets = collect_ownership_targets(&config.app_dir)?;
  let mut args = Vec::with_capacity(targets.len() + 3);
  args.push("-h".to_owned());
  args.push(owner);
  args.push("--".to_owned());
  args.extend(targets.into_iter().map(|path| path.display().to_string()));
  run_checked(runner, &CommandSpec::new("chown").args(args)).await?;
  Ok(())
}

/// Writes, verifies, and activates the systemd `.socket` and `@.service` units.
///
/// # Errors
///
/// Returns an error if writing unit files, `systemd-analyze verify`, or `systemctl` fails.
pub async fn install_systemd_units(
  runner: &impl CommandRunner,
  paths: &HostPaths,
  config: &InstanceConfig,
) -> Result<(PathBuf, PathBuf)> {
  fs::create_dir_all(&paths.systemd_dir)?;
  let socket_name = format!("botge-control-{}.socket", config.name);
  let service_name = format!("botge-control-{}@.service", config.name);
  let socket_path = paths.systemd_dir.join(&socket_name);
  let service_path = paths.systemd_dir.join(&service_name);

  write_unit(&socket_path, &templates::render_socket_unit(config))?;
  write_unit(&service_path, &templates::render_service_unit(config))?;

  let sock_str = socket_path.display().to_string();
  let svc_str = service_path.display().to_string();
  run_all_checked(
    runner,
    &[
      CommandSpec::new("systemd-analyze").args(["verify", &sock_str, &svc_str]),
      CommandSpec::new("systemctl").args(["daemon-reload"]),
      CommandSpec::new("systemctl").args(["enable", &socket_name]),
      CommandSpec::new("systemctl").args(["restart", &socket_name]),
    ],
  )
  .await?;
  Ok((socket_path, service_path))
}

/// Writes a systemd unit file with `0644` permissions.
///
/// # Errors
///
/// Returns an error if writing or setting permissions fails.
fn write_unit(path: &Path, content: &str) -> Result<()> {
  crate::write_atomic(path, content.as_bytes(), 0o644)
}

#[cfg(test)]
#[path = "setup_tests.rs"]
mod tests;
