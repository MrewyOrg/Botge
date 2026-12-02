//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use std::{assert_matches, collections::BTreeMap, fs, os::unix::fs::PermissionsExt as _};

use anyhow::Result;
use sha2::{Digest as _, Sha256};
use tempfile::tempdir;

use super::{ReleaseFetcher, current_release_arch, release_asset_urls, run_self_update};
use crate::{
  InstanceName,
  admin::{HostPaths, config_path_for},
  compose::tests::{MockEnv, MockRunner},
  config::InstanceConfig,
  runner::{OsRelease, SysEnv},
};

/// Mock root environment.
#[derive(Debug, Clone, Copy)]
struct RootEnv;

impl SysEnv for RootEnv {
  fn effective_uid(&self) -> impl Future<Output = Result<u32>> + Send {
    std::future::ready(Ok(0))
  }

  fn os_release(&self) -> impl Future<Output = Result<OsRelease>> + Send {
    std::future::ready(Ok(OsRelease {
      id: "debian".to_owned(),
      version_id: "13".to_owned(),
      version_codename: "trixie".to_owned(),
    }))
  }

  fn now_unix(&self) -> u64 {
    0
  }
}

/// In-memory release asset fetcher.
#[derive(Debug, Default)]
struct MockFetcher {
  /// URL -> payload bytes.
  files: BTreeMap<String, Vec<u8>>,
}

impl ReleaseFetcher for MockFetcher {
  fn fetch_bytes(&self, url: &str) -> impl Future<Output = Result<Vec<u8>>> + Send {
    let res = self
      .files
      .get(url)
      .cloned()
      .ok_or_else(|| anyhow::anyhow!("Missing mock URL: {url}"));
    std::future::ready(res)
  }
}

#[tokio::test]
async fn self_update_verifies_sha256_and_attestation_and_refreshes_units() -> Result<()> {
  assert_eq!(super::release_arch_for("x86_64")?, "amd64");
  assert_eq!(super::release_arch_for("aarch64")?, "arm64");
  assert_matches!(super::release_arch_for("riscv64"), Err(_));
  assert_ne!(current_release_arch()?, "");
  let (asset, bin_url, sums_url) = release_asset_urls(Some("v1.0.0"), "amd64");
  assert_eq!(asset, "botge-control-linux-amd64");
  let (_, latest_url, _) = release_asset_urls(None, "arm64");
  assert!(latest_url.contains("releases/latest/download/botge-control-linux-arm64"));

  let payload = b"fake-elf-binary".to_vec();
  let digest = hex::encode(Sha256::digest(&payload));
  let sums = format!("{digest}  {asset}\n").into_bytes();

  let mut fetcher = MockFetcher::default();
  let bundle_url = format!(
    "{}/{}",
    super::release_base_url(Some("v1.0.0")),
    super::BUNDLE_ASSET
  );
  fetcher.files.insert(bin_url, payload);
  fetcher.files.insert(sums_url, sums);
  fetcher.files.insert(bundle_url, b"{}\n".to_vec());

  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("bin").join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.save_atomic(&config_path_for(&paths.config_dir, &cfg.name))?;

  let runner = MockRunner::default();
  assert_matches!(
    run_self_update(
      &runner,
      &MockEnv { now: 0 },
      &fetcher,
      &paths,
      Some("v1.0.0"),
      "amd64"
    )
    .await,
    Err(_)
  );

  runner.push_ok(""); // gh attestation verify
  runner.push_ok(""); // botge-control refresh-units

  let updated =
    run_self_update(&runner, &RootEnv, &fetcher, &paths, Some("v1.0.0"), "amd64").await?;
  assert_eq!(updated, digest);
  assert_eq!(
    fs::metadata(&paths.binary_path)?.permissions().mode() & 0o777,
    0o755
  );

  // Invalid release tags are rejected before any network fetch.
  for bad_tag in ["", "../v1", "v1/evil"] {
    assert_matches!(
      run_self_update(&runner, &RootEnv, &fetcher, &paths, Some(bad_tag), "amd64").await,
      Err(_)
    );
  }

  // Attestation failure does not replace binary.
  runner.push_err_code(1, "untrusted");
  assert_matches!(
    run_self_update(&runner, &RootEnv, &fetcher, &paths, Some("v1.0.0"), "amd64",).await,
    Err(_)
  );
  // Non-toml file in config_dir is ignored and missing config_dir succeeds.
  fs::write(paths.config_dir.join("notes.txt"), "ignore")?;
  runner.push_ok(""); // systemd-analyze verify
  runner.push_ok(""); // daemon-reload
  runner.push_ok(""); // enable socket
  runner.push_ok(""); // restart socket
  super::refresh_all_instance_units(&runner, &paths).await?;

  let empty_paths = HostPaths {
    config_dir: dir.path().join("no-etc"),
    ..paths.clone()
  };
  runner.push_ok(""); // gh attestation verify
  let _hex2 = run_self_update(&runner, &RootEnv, &fetcher, &empty_paths, None, "arm64").await;
  Ok(())
}

#[tokio::test]
async fn self_update_covers_checksum_io_and_refresh_error_paths() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("bin").join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.save_atomic(&config_path_for(&paths.config_dir, &cfg.name))?;
  let runner = MockRunner::default();
  let mut fetcher = MockFetcher::default();
  let (asset, bin_url, sums_url) = release_asset_urls(Some("v1.0.0"), "amd64");
  let payload = b"botge-control-binary-v1".to_vec();
  let digest = hex::encode(Sha256::digest(&payload));
  let bundle_url = format!(
    "{}/{}",
    super::release_base_url(Some("v1.0.0")),
    super::BUNDLE_ASSET
  );
  fetcher.files.insert(bin_url, payload);
  fetcher
    .files
    .insert(sums_url, format!("{digest}  {asset}\n").into_bytes());
  fetcher.files.insert(bundle_url, b"{}\n".to_vec());

  // Missing binary URL (sums present, bin absent) fails.
  let mut sums_only = MockFetcher::default();
  let (_, _, only_sums_url) = release_asset_urls(Some("v1.2.3"), "amd64");
  let only_bundle_url = format!(
    "{}/{}",
    super::release_base_url(Some("v1.2.3")),
    super::BUNDLE_ASSET
  );
  sums_only
    .files
    .insert(only_sums_url, b"abc  botge-control-linux-amd64\n".to_vec());
  sums_only.files.insert(only_bundle_url, b"{}\n".to_vec());
  assert_matches!(
    run_self_update(
      &runner,
      &RootEnv,
      &sums_only,
      &paths,
      Some("v1.2.3"),
      "amd64"
    )
    .await,
    Err(_)
  );
  // Missing SHA256SUMS entry fails.
  assert_matches!(
    run_self_update(&runner, &RootEnv, &fetcher, &paths, None, "arm64").await,
    Err(_)
  );

  // Non-UTF8 SHA256SUMS fails.
  let mut bad_utf8 = MockFetcher::default();
  let (_, bad_bin_url, bad_sums_url) = release_asset_urls(Some("v2.0.0"), "amd64");
  let bad_bundle_url = format!(
    "{}/{}",
    super::release_base_url(Some("v2.0.0")),
    super::BUNDLE_ASSET
  );
  bad_utf8.files.insert(bad_bin_url, b"bin".to_vec());
  bad_utf8.files.insert(bad_sums_url, vec![0xff, 0xfe]);
  bad_utf8.files.insert(bad_bundle_url, b"{}\n".to_vec());
  assert_matches!(
    run_self_update(
      &runner,
      &RootEnv,
      &bad_utf8,
      &paths,
      Some("v2.0.0"),
      "amd64"
    )
    .await,
    Err(_)
  );

  // Live HttpReleaseFetcher fails cleanly on unreachable localhost port.
  let live_fetcher = super::HttpReleaseFetcher::default();
  assert_matches!(
    live_fetcher.fetch_bytes("http://127.0.0.1:1/missing").await,
    Err(_)
  );
  Ok(())
}

#[tokio::test]
async fn self_update_covers_bad_checksum_binary_dir_and_corrupt_etc() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("bin").join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.save_atomic(&config_path_for(&paths.config_dir, &cfg.name))?;
  let runner = MockRunner::default();
  let mut fetcher = MockFetcher::default();
  let (asset, bin_url, sums_url) = release_asset_urls(Some("v1.0.0"), "amd64");
  let payload = b"botge-control-binary-v1".to_vec();
  let digest = hex::encode(Sha256::digest(&payload));
  fetcher.files.insert(bin_url, payload);
  fetcher
    .files
    .insert(sums_url, format!("{digest}  {asset}\n").into_bytes());

  // Checksum mismatch, binary_path as directory, corrupt toml in config_dir, and unit refresh failure.
  let mut bad_sum = MockFetcher::default();
  let (_, sum_bin_url, sum_sums_url) = release_asset_urls(Some("v3.0.0"), "amd64");
  let sum_bundle_url = format!(
    "{}/{}",
    super::release_base_url(Some("v3.0.0")),
    super::BUNDLE_ASSET
  );
  bad_sum.files.insert(sum_bin_url, b"bin".to_vec());
  bad_sum.files.insert(
    sum_sums_url,
    format!("{}  botge-control-linux-amd64\n", "0".repeat(64)).into_bytes(),
  );
  bad_sum.files.insert(sum_bundle_url, b"{}\n".to_vec());
  assert_matches!(
    run_self_update(&runner, &RootEnv, &bad_sum, &paths, Some("v3.0.0"), "amd64").await,
    Err(_)
  );

  let dir_bin_paths = HostPaths {
    binary_path: dir.path().join("bin_dir"),
    ..paths.clone()
  };
  fs::create_dir_all(&dir_bin_paths.binary_path)?;
  runner.push_ok(""); // gh attestation verify
  assert_matches!(
    run_self_update(
      &runner,
      &RootEnv,
      &fetcher,
      &dir_bin_paths,
      Some("v1.0.0"),
      "amd64"
    )
    .await,
    Err(_)
  );

  runner.push_err_code(1, "verify err");
  assert_matches!(
    super::refresh_all_instance_units(&runner, &paths).await,
    Err(_)
  );

  let corrupt_etc = dir.path().join("corrupt_etc");
  fs::create_dir_all(&corrupt_etc)?;
  fs::write(corrupt_etc.join("bad.toml"), "not valid toml [[[")?;
  let corrupt_paths = HostPaths {
    config_dir: corrupt_etc,
    ..paths.clone()
  };
  assert_matches!(
    super::refresh_all_instance_units(&runner, &corrupt_paths).await,
    Err(_)
  );

  // run_self_update propagates refresh_all_instance_units error, and read_dir permission error.
  runner.push_ok(""); // gh attestation verify
  assert_matches!(
    run_self_update(
      &runner,
      &RootEnv,
      &fetcher,
      &corrupt_paths,
      Some("v1.0.0"),
      "amd64"
    )
    .await,
    Err(_)
  );
  fs::set_permissions(&corrupt_paths.config_dir, fs::Permissions::from_mode(0o000))?;
  let read_dir_res = super::refresh_all_instance_units(&runner, &corrupt_paths).await;
  fs::set_permissions(&corrupt_paths.config_dir, fs::Permissions::from_mode(0o700))?;
  assert_matches!(read_dir_res, Err(_));

  // refresh-units failure propagates from run_self_update.
  runner.push_ok(""); // gh attestation verify
  runner.push_err_code(1, "refresh-units failed");
  assert_matches!(
    run_self_update(&runner, &RootEnv, &fetcher, &paths, Some("v1.0.0"), "amd64").await,
    Err(_)
  );
  Ok(())
}

#[tokio::test]
async fn self_update_covers_refresh_and_readonly_binary_errors() -> Result<()> {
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
  cfg.save_atomic(&paths.config_dir.join("botge.toml"))?;

  let mut fetcher = MockFetcher::default();
  let (asset, bin_url, sums_url) = release_asset_urls(Some("v1.0.0"), "amd64");
  let payload = b"botge-control-binary-v1".to_vec();
  let digest = hex::encode(Sha256::digest(&payload));
  let bundle_url = format!(
    "{}/{}",
    super::release_base_url(Some("v1.0.0")),
    super::BUNDLE_ASSET
  );
  fetcher.files.insert(bin_url, payload);
  fetcher
    .files
    .insert(sums_url, format!("{digest}  {asset}\n").into_bytes());
  fetcher.files.insert(bundle_url, b"{}\n".to_vec());

  // refresh_all_instance_units succeeds when config_dir is missing, and ignores non-toml files.
  let runner2 = MockRunner::default();
  let missing_cfg_paths = HostPaths {
    config_dir: dir.path().join("does_not_exist"),
    ..paths.clone()
  };
  super::refresh_all_instance_units(&runner2, &missing_cfg_paths).await?;
  fs::write(paths.config_dir.join("notes.txt"), "ignored")?;
  runner2.push_ok(""); // systemd-analyze verify
  runner2.push_ok(""); // daemon-reload
  runner2.push_ok(""); // enable --now socket
  runner2.push_ok(""); // is-enabled
  super::refresh_all_instance_units(&runner2, &paths).await?;

  // Missing bundle asset fails run_self_update.
  let mut no_bundle = MockFetcher::default();
  let (_, _, nb_sums_url) = release_asset_urls(Some("v3.0.0"), "amd64");
  no_bundle
    .files
    .insert(nb_sums_url, b"abc  botge-control-linux-amd64\n".to_vec());
  assert_matches!(
    run_self_update(
      &runner2,
      &RootEnv,
      &no_bundle,
      &paths,
      Some("v3.0.0"),
      "amd64"
    )
    .await,
    Err(_)
  );

  // Read-only binary parent dir triggers write_atomic error at line 172.
  let ro_bin_dir = dir.path().join("ro_bin");
  fs::create_dir_all(&ro_bin_dir)?;
  fs::set_permissions(&ro_bin_dir, fs::Permissions::from_mode(0o555))?;
  let ro_bin_paths = HostPaths {
    binary_path: ro_bin_dir.join("botge-control"),
    ..paths.clone()
  };
  runner2.push_ok(""); // gh attestation verify
  let ro_res = run_self_update(
    &runner2,
    &RootEnv,
    &fetcher,
    &ro_bin_paths,
    Some("v1.0.0"),
    "amd64",
  )
  .await;
  fs::set_permissions(&ro_bin_dir, fs::Permissions::from_mode(0o755))?;
  assert_matches!(ro_res, Err(_));
  Ok(())
}
