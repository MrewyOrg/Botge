//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use std::{collections::BTreeMap, fs, os::unix::fs::PermissionsExt as _};

use anyhow::Result;
use serde_json::json;
use sha2::{Digest as _, Sha256};
use tempfile::tempdir;
use tokio::{
  io::{AsyncReadExt as _, AsyncWriteExt as _},
  net::TcpListener,
};

use super::{
  BUNDLE_ASSET, ReleaseFetcher, binary_asset_name, current_release_arch, ghcr_blob_url,
  ghcr_manifest_url, ghcr_token_url, run_self_update,
};
use crate::{
  InstanceName,
  admin::{HostPaths, config_path_for},
  compose::tests::{MockEnv, MockRunner, assert_err_contains},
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

/// In-memory GHCR artifact fetcher.
#[derive(Debug, Default)]
struct MockFetcher {
  /// URL -> payload bytes.
  files: BTreeMap<String, Vec<u8>>,
}

impl ReleaseFetcher for MockFetcher {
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
      .ok_or_else(|| anyhow::anyhow!("Missing mock URL: {url}"));
    std::future::ready(res)
  }
}

/// Registers a complete GHCR token, OCI manifest, and blob entries in `fetcher`.
fn insert_ghcr_release(
  fetcher: &mut MockFetcher,
  tag: &str,
  asset_name: &str,
  bin_bytes: &[u8],
  sums_bytes: &[u8],
  bundle_bytes: &[u8],
) {
  let bin_digest = format!("sha256:{}", hex::encode(Sha256::digest(bin_bytes)));
  let sums_digest = format!("sha256:{}", hex::encode(Sha256::digest(sums_bytes)));
  let bundle_digest = format!("sha256:{}", hex::encode(Sha256::digest(bundle_bytes)));

  fetcher
    .files
    .insert(ghcr_token_url(), br#"{"token":"test-tok"}"#.to_vec());
  let manifest = json!({
    "layers": [
      {
        "digest": bin_digest,
        "annotations": { "org.opencontainers.image.title": asset_name }
      },
      {
        "digest": sums_digest,
        "annotations": { "org.opencontainers.image.title": "SHA256SUMS" }
      },
      {
        "digest": bundle_digest,
        "annotations": { "org.opencontainers.image.title": BUNDLE_ASSET }
      }
    ]
  });
  fetcher
    .files
    .insert(ghcr_manifest_url(tag), manifest.to_string().into_bytes());
  fetcher
    .files
    .insert(ghcr_blob_url(&bin_digest), bin_bytes.to_vec());
  fetcher
    .files
    .insert(ghcr_blob_url(&sums_digest), sums_bytes.to_vec());
  fetcher
    .files
    .insert(ghcr_blob_url(&bundle_digest), bundle_bytes.to_vec());
}

#[tokio::test]
async fn self_update_verifies_sha256_and_attestation_and_refreshes_units() -> Result<()> {
  assert_eq!(super::release_arch_for("x86_64")?, "amd64");
  assert_eq!(super::release_arch_for("aarch64")?, "arm64");
  assert_err_contains(super::release_arch_for("riscv64"), "Unsupported");
  assert_ne!(current_release_arch()?, "");
  let asset = binary_asset_name("amd64");
  assert_eq!(asset, "botge-control-linux-amd64");
  assert!(ghcr_manifest_url("latest").ends_with("/manifests/latest"));

  let payload = b"fake-elf-binary".to_vec();
  let digest = hex::encode(Sha256::digest(&payload));
  let sums = format!("{digest}  {asset}\n").into_bytes();

  let mut fetcher = MockFetcher::default();
  insert_ghcr_release(&mut fetcher, "v1.0.0", &asset, &payload, &sums, b"{}\n");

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
  runner.push_ok(""); // gh attestation verify
  runner.push_ok(""); // botge-control refresh-units

  let actual =
    run_self_update(&runner, &RootEnv, &fetcher, &paths, Some("v1.0.0"), "amd64").await?;
  assert_eq!(actual, digest);
  assert_eq!(fs::read(&paths.binary_path)?, payload);
  let verify_spec = runner
    .recorded()
    .iter()
    .find(|s| s.program == "gh")
    .cloned();
  assert!(
    verify_spec
      .as_ref()
      .is_some_and(|s| s.args.iter().any(|a| a == "--bundle"))
  );
  assert!(
    verify_spec
      .as_ref()
      .is_some_and(|s| s.args.iter().any(|a| a == "--signer-workflow"))
  );

  // Also cover refresh_all_instance_units directly.
  runner.push_ok(""); // systemd-analyze verify
  runner.push_ok(""); // daemon-reload
  runner.push_ok(""); // enable --now socket
  runner.push_ok(""); // is-enabled
  super::refresh_all_instance_units(&runner, &paths).await?;

  // Attestation failure rejects update before writing binary_path.
  let bin_before = fs::read(&paths.binary_path)?;
  runner.push_err_code(1, "bad attestation");
  assert_err_contains(
    run_self_update(&runner, &RootEnv, &fetcher, &paths, Some("v1.0.0"), "amd64").await,
    "attestation",
  );
  assert_eq!(fs::read(&paths.binary_path)?, bin_before);
  runner.assert_drained();

  // Non-root caller and invalid tags are rejected.
  let non_root = MockEnv { now: 0 };
  assert_err_contains(
    run_self_update(&runner, &non_root, &fetcher, &paths, None, "amd64").await,
    "root",
  );
  for bad_tag in ["", "../v1", "v1/../../etc", "bad tag"] {
    assert_err_contains(
      run_self_update(&runner, &RootEnv, &fetcher, &paths, Some(bad_tag), "amd64").await,
      "Release version tag",
    );
  }
  Ok(())
}

#[tokio::test]
async fn self_update_covers_ghcr_token_manifest_and_blob_errors() -> Result<()> {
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
  let asset = binary_asset_name("amd64");

  // 1) Token fetch/JSON/empty errors.
  let mut fetcher = MockFetcher::default();
  assert_err_contains(
    run_self_update(&runner, &RootEnv, &fetcher, &paths, None, "amd64").await,
    "Missing mock URL",
  );
  fetcher.files.insert(ghcr_token_url(), b"not-json".to_vec());
  assert_err_contains(
    run_self_update(&runner, &RootEnv, &fetcher, &paths, None, "amd64").await,
    "Invalid GHCR token JSON",
  );
  fetcher
    .files
    .insert(ghcr_token_url(), br#"{"token":""}"#.to_vec());
  assert_err_contains(
    run_self_update(&runner, &RootEnv, &fetcher, &paths, None, "amd64").await,
    "empty token",
  );

  // 2) Manifest fetch/JSON/layer errors.
  fetcher
    .files
    .insert(ghcr_token_url(), br#"{"token":"tok"}"#.to_vec());
  assert_err_contains(
    run_self_update(&runner, &RootEnv, &fetcher, &paths, None, "amd64").await,
    "Missing mock URL",
  );
  fetcher
    .files
    .insert(ghcr_manifest_url("latest"), b"bad-json".to_vec());
  assert_err_contains(
    run_self_update(&runner, &RootEnv, &fetcher, &paths, None, "amd64").await,
    "Invalid OCI manifest JSON",
  );
  fetcher
    .files
    .insert(ghcr_manifest_url("latest"), br#"{"layers":[]}"#.to_vec());
  assert_err_contains(
    run_self_update(&runner, &RootEnv, &fetcher, &paths, None, "amd64").await,
    "Missing OCI layer",
  );
  fetcher.files.insert(
    ghcr_manifest_url("latest"),
    json!({
      "layers": [{ "digest": "md5:1234", "annotations": { "org.opencontainers.image.title": asset } }]
    })
    .to_string()
    .into_bytes(),
  );
  assert_err_contains(
    run_self_update(&runner, &RootEnv, &fetcher, &paths, None, "amd64").await,
    "Invalid OCI layer digest",
  );
  Ok(())
}

#[tokio::test]
async fn self_update_covers_ghcr_blob_and_utf8_errors() -> Result<()> {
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
  let asset = binary_asset_name("amd64");
  let mut fetcher = MockFetcher::default();

  // Missing blobs, digest mismatch, and non-UTF8 SHA256SUMS.
  let payload = b"bin".to_vec();
  let sums = format!("{}  {asset}\n", hex::encode(Sha256::digest(&payload))).into_bytes();
  insert_ghcr_release(&mut fetcher, "v2.0.0", &asset, &payload, &sums, b"{}\n");
  let sums_dig = format!("sha256:{}", hex::encode(Sha256::digest(&sums)));
  let bundle_dig = format!("sha256:{}", hex::encode(Sha256::digest(b"{}\n")));
  let bin_dig = format!("sha256:{}", hex::encode(Sha256::digest(&payload)));

  let saved_bin = fetcher
    .files
    .remove(&ghcr_blob_url(&bin_dig))
    .unwrap_or_default();
  assert_err_contains(
    run_self_update(&runner, &RootEnv, &fetcher, &paths, Some("v2.0.0"), "amd64").await,
    "Missing mock URL",
  );
  fetcher
    .files
    .insert(ghcr_blob_url(&bin_dig), b"tampered".to_vec());
  assert_err_contains(
    run_self_update(&runner, &RootEnv, &fetcher, &paths, Some("v2.0.0"), "amd64").await,
    "blob digest mismatch",
  );
  fetcher.files.insert(ghcr_blob_url(&bin_dig), saved_bin);

  let saved_bundle = fetcher
    .files
    .remove(&ghcr_blob_url(&bundle_dig))
    .unwrap_or_default();
  assert_err_contains(
    run_self_update(&runner, &RootEnv, &fetcher, &paths, Some("v2.0.0"), "amd64").await,
    "Missing mock URL",
  );
  fetcher
    .files
    .insert(ghcr_blob_url(&bundle_dig), saved_bundle);

  fetcher.files.remove(&ghcr_blob_url(&sums_dig));
  assert_err_contains(
    run_self_update(&runner, &RootEnv, &fetcher, &paths, Some("v2.0.0"), "amd64").await,
    "Missing mock URL",
  );

  // Non-UTF8 SHA256SUMS.
  insert_ghcr_release(
    &mut fetcher,
    "v2.1.0",
    &asset,
    &payload,
    &[0xff, 0xfe],
    b"{}\n",
  );
  assert_err_contains(
    run_self_update(&runner, &RootEnv, &fetcher, &paths, Some("v2.1.0"), "amd64").await,
    "not valid UTF-8",
  );
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn http_release_fetcher_fetches_headers_and_reports_errors() -> Result<()> {
  let listener = TcpListener::bind("127.0.0.1:0").await?;
  let addr = listener.local_addr()?;
  let server = tokio::spawn(async move {
    let mut requests = Vec::new();
    for (status, body) in [
      ("200 OK", b"hello-bytes".as_slice()),
      ("200 OK", b"plain-bytes".as_slice()),
      ("404 Not Found", b"".as_slice()),
    ] {
      if let Ok((mut stream, _)) = listener.accept().await {
        let mut req_bytes = Vec::new();
        let mut buf = [0u8; 2048];
        while !req_bytes.windows(4).any(|window| window == b"\r\n\r\n") && req_bytes.len() < 16_384
        {
          match stream.read(&mut buf).await {
            Ok(0) | Err(_) => break,
            Ok(n) => {
              if let Some(chunk) = buf.get(..n) {
                req_bytes.extend_from_slice(chunk);
              }
            }
          }
        }
        requests.push(String::from_utf8_lossy(&req_bytes).to_ascii_lowercase());
        let resp = format!(
          "HTTP/1.1 {status}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
          body.len()
        );
        drop(stream.write_all(resp.as_bytes()).await);
        drop(stream.write_all(body).await);
      }
    }
    requests
  });
  let live_fetcher = super::HttpReleaseFetcher::default();
  let got = live_fetcher
    .fetch_bytes(
      &format!("http://{addr}/asset"),
      Some("tok"),
      Some("application/json"),
    )
    .await?;
  assert_eq!(got, b"hello-bytes");
  let got_plain = live_fetcher
    .fetch_bytes(&format!("http://{addr}/plain"), None, None)
    .await?;
  assert_eq!(got_plain, b"plain-bytes");
  assert_err_contains(
    live_fetcher
      .fetch_bytes(&format!("http://{addr}/missing"), None, None)
      .await,
    "HTTP error fetching release URL.",
  );
  let seen_requests = server.await?;
  let first = seen_requests.first().map_or("", String::as_str);
  assert!(first.contains("user-agent: botge-control"));
  assert!(first.contains("authorization: bearer tok"));
  assert!(first.contains("accept: application/json"));
  let second = seen_requests.get(1).map_or("", String::as_str);
  assert!(!second.contains("authorization:"));

  let closed_port = TcpListener::bind("127.0.0.1:0").await?;
  let closed_addr = closed_port.local_addr()?;
  drop(closed_port);
  assert_err_contains(
    live_fetcher
      .fetch_bytes(
        &format!("http://{closed_addr}/missing"),
        Some("tok"),
        Some("application/json"),
      )
      .await,
    "Failed to fetch release URL.",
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
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.home_dir = paths.home_base.join("botge");
  cfg.app_dir = cfg.home_dir.join("botge");
  cfg.save_atomic(&paths.config_dir.join("botge.toml"))?;

  let runner = MockRunner::default();
  let asset = binary_asset_name("amd64");
  let payload = b"botge-control-binary-v1".to_vec();
  let digest = hex::encode(Sha256::digest(&payload));
  let sums = format!("{digest}  {asset}\n").into_bytes();

  let mut fetcher = MockFetcher::default();
  insert_ghcr_release(&mut fetcher, "v1.0.0", &asset, &payload, &sums, b"{}\n");

  let mut bad_sum_fetcher = MockFetcher::default();
  insert_ghcr_release(
    &mut bad_sum_fetcher,
    "v3.0.0",
    &asset,
    b"binary-bytes",
    format!("{}  {asset}\n", "0".repeat(64)).as_bytes(),
    b"{}\n",
  );
  assert_err_contains(
    run_self_update(
      &runner,
      &RootEnv,
      &bad_sum_fetcher,
      &paths,
      Some("v3.0.0"),
      "amd64",
    )
    .await,
    "SHA-256 mismatch",
  );

  let dir_bin = dir.path().join("bin_is_dir");
  fs::create_dir_all(&dir_bin)?;
  let dir_bin_paths = HostPaths {
    binary_path: dir_bin,
    ..paths.clone()
  };
  runner.push_ok(""); // gh attestation verify
  assert_err_contains(
    run_self_update(
      &runner,
      &RootEnv,
      &fetcher,
      &dir_bin_paths,
      Some("v1.0.0"),
      "amd64",
    )
    .await,
    "directory",
  );

  runner.push_err_code(1, "verify err");
  assert_err_contains(
    super::refresh_all_instance_units(&runner, &paths).await,
    "systemd-analyze",
  );

  let corrupt_etc = dir.path().join("corrupt_etc");
  fs::create_dir_all(&corrupt_etc)?;
  fs::write(corrupt_etc.join("bad.toml"), "not valid toml [[[")?;
  let corrupt_paths = HostPaths {
    config_dir: corrupt_etc,
    ..paths.clone()
  };
  assert_err_contains(
    super::refresh_all_instance_units(&runner, &corrupt_paths).await,
    "parse",
  );

  fs::set_permissions(&corrupt_paths.config_dir, fs::Permissions::from_mode(0o000))?;
  let read_dir_res = super::refresh_all_instance_units(&runner, &corrupt_paths).await;
  fs::set_permissions(&corrupt_paths.config_dir, fs::Permissions::from_mode(0o700))?;
  assert_err_contains(read_dir_res, "Permission denied");
  runner.assert_drained();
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
  let runner = MockRunner::default();
  let asset = binary_asset_name("amd64");
  let payload = b"botge-control-binary-v1".to_vec();
  let digest = hex::encode(Sha256::digest(&payload));
  let sums = format!("{digest}  {asset}\n").into_bytes();
  let mut fetcher = MockFetcher::default();
  insert_ghcr_release(&mut fetcher, "v1.0.0", &asset, &payload, &sums, b"{}\n");

  // refresh-units failure propagates from run_self_update.
  runner.push_ok(""); // gh attestation verify
  runner.push_err_code(1, "refresh-units failed");
  assert_err_contains(
    run_self_update(&runner, &RootEnv, &fetcher, &paths, Some("v1.0.0"), "amd64").await,
    "refresh-units failed",
  );
  runner.assert_drained();

  // refresh_all_instance_units succeeds when config_dir is missing, ignores non-toml files.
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

  // Read-only binary parent dir triggers write_atomic error.
  let ro_bin_dir = dir.path().join("ro_bin");
  fs::create_dir_all(&ro_bin_dir)?;
  fs::set_permissions(&ro_bin_dir, fs::Permissions::from_mode(0o555))?;
  let ro_bin_paths = HostPaths {
    binary_path: ro_bin_dir.join("botge-control"),
    ..paths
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
  assert_err_contains(ro_res, "Permission denied");
  runner2.assert_drained();
  Ok(())
}

fn seed_pqc_ghcr_release(
  fetcher: &mut MockFetcher,
  asset: &str,
  payload: &[u8],
  sums: &[u8],
  sig_bytes: Option<&[u8]>,
) {
  let bin_hex = hex::encode(Sha256::digest(payload));
  let bin_dig = format!("sha256:{bin_hex}");
  let sums_dig = format!("sha256:{}", hex::encode(Sha256::digest(sums)));
  let bundle_dig = format!("sha256:{}", hex::encode(Sha256::digest(b"{}\n")));
  let mut layers = vec![
    serde_json::json!({
      "digest": bin_dig,
      "annotations": { "org.opencontainers.image.title": asset }
    }),
    serde_json::json!({
      "digest": sums_dig,
      "annotations": { "org.opencontainers.image.title": "SHA256SUMS" }
    }),
    serde_json::json!({
      "digest": bundle_dig,
      "annotations": { "org.opencontainers.image.title": BUNDLE_ASSET }
    }),
  ];
  if let Some(sig) = sig_bytes {
    let sig_dig = format!("sha256:{}", hex::encode(Sha256::digest(sig)));
    layers.push(serde_json::json!({
      "digest": sig_dig,
      "annotations": { "org.opencontainers.image.title": super::PQC_SIG_ASSET }
    }));
    fetcher.files.insert(ghcr_blob_url(&sig_dig), sig.to_vec());
  }
  fetcher
    .files
    .insert(ghcr_token_url(), br#"{"token":"tok"}"#.to_vec());
  fetcher.files.insert(
    ghcr_manifest_url("v3.0.0"),
    serde_json::to_vec(&serde_json::json!({ "layers": layers })).unwrap_or_default(),
  );
  fetcher
    .files
    .insert(ghcr_blob_url(&bin_dig), payload.to_vec());
  fetcher
    .files
    .insert(ghcr_blob_url(&sums_dig), sums.to_vec());
  fetcher
    .files
    .insert(ghcr_blob_url(&bundle_dig), b"{}\n".to_vec());
}

#[tokio::test]
async fn self_update_enforces_pqc_signature_policy() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let asset = binary_asset_name("amd64");
  let payload = b"pqc-bin".to_vec();
  let bin_hex = hex::encode(Sha256::digest(&payload));
  let sums = format!("{bin_hex}  {asset}\n").into_bytes();
  let signer =
    botge_pqc::HybridSigningKey::from_seed([0x88_u8; botge_pqc::sig::HYBRID_SIG_SEED_LEN]);
  let trust_store = botge_pqc::PinnedTrustStore::single(signer.verifying_key())?;
  let valid_sig = serde_json::to_vec(&botge_pqc::sign_release_sums(&sums, &signer))?;

  let strict_policy = super::PqcUpdatePolicy {
    trust_store: trust_store.clone(),
    legacy_unsigned: super::LegacyUnsignedPolicy::Reject,
  };
  let legacy_policy = super::PqcUpdatePolicy {
    trust_store,
    legacy_unsigned: super::LegacyUnsignedPolicy::Allow,
  };
  let strict_req = super::UpdateRequest {
    version: Some("v3.0.0"),
    arch: "amd64",
    policy: &strict_policy,
  };
  let legacy_req = super::UpdateRequest {
    version: Some("v3.0.0"),
    arch: "amd64",
    policy: &legacy_policy,
  };

  let mut signed_fetcher = MockFetcher::default();
  seed_pqc_ghcr_release(
    &mut signed_fetcher,
    &asset,
    &payload,
    &sums,
    Some(&valid_sig),
  );
  let runner = MockRunner::default();
  runner.push_ok(""); // gh attestation verify
  runner.push_ok(""); // refresh-units
  assert_eq!(
    super::run_self_update_with_policy(&runner, &RootEnv, &signed_fetcher, &paths, &strict_req)
      .await?,
    bin_hex
  );

  let mut unsigned_fetcher = MockFetcher::default();
  seed_pqc_ghcr_release(&mut unsigned_fetcher, &asset, &payload, &sums, None);
  assert_err_contains(
    super::run_self_update_with_policy(&runner, &RootEnv, &unsigned_fetcher, &paths, &strict_req)
      .await,
    super::PQC_SIG_ASSET,
  );
  runner.push_ok(""); // gh attestation verify
  runner.push_ok(""); // refresh-units
  drop(
    super::run_self_update_with_policy(&runner, &RootEnv, &unsigned_fetcher, &paths, &legacy_req)
      .await?,
  );

  let mut bad_sig_fetcher = MockFetcher::default();
  seed_pqc_ghcr_release(&mut bad_sig_fetcher, &asset, &payload, &sums, Some(b"{"));
  assert_err_contains(
    super::run_self_update_with_policy(&runner, &RootEnv, &bad_sig_fetcher, &paths, &legacy_req)
      .await,
    "SHA256SUMS.pqc.sig",
  );
  runner.assert_drained();
  Ok(())
}

#[tokio::test]
async fn self_update_rejects_malformed_pqc_sig_layer_digest() -> Result<()> {
  let dir = tempdir()?;
  let paths = HostPaths {
    config_dir: dir.path().join("etc"),
    systemd_dir: dir.path().join("systemd"),
    apt_keyrings_dir: dir.path().join("keyrings"),
    apt_sources_dir: dir.path().join("sources"),
    binary_path: dir.path().join("botge-control"),
    home_base: dir.path().join("var"),
  };
  let asset = binary_asset_name("amd64");
  let payload = b"pqc-bin".to_vec();
  let bin_hex = hex::encode(Sha256::digest(&payload));
  let sums = format!("{bin_hex}  {asset}\n").into_bytes();
  let signer =
    botge_pqc::HybridSigningKey::from_seed([0x88_u8; botge_pqc::sig::HYBRID_SIG_SEED_LEN]);
  let legacy_policy = super::PqcUpdatePolicy {
    trust_store: botge_pqc::PinnedTrustStore::single(signer.verifying_key())?,
    legacy_unsigned: super::LegacyUnsignedPolicy::Allow,
  };
  let legacy_req = super::UpdateRequest {
    version: Some("v3.0.0"),
    arch: "amd64",
    policy: &legacy_policy,
  };
  let runner = MockRunner::default();

  // Present PQC sig layer with a non-sha256 digest fails even with LegacyUnsignedPolicy::Allow.
  let mut bad_digest_fetcher = MockFetcher::default();
  let bin_digest = format!("sha256:{bin_hex}");
  let sums_digest = format!("sha256:{}", hex::encode(Sha256::digest(&sums)));
  let bundle_digest = format!("sha256:{}", hex::encode(Sha256::digest(b"bundle")));
  let manifest_bad_pqc = serde_json::json!({
    "layers": [
      { "digest": bin_digest, "annotations": { "org.opencontainers.image.title": asset } },
      { "digest": sums_digest, "annotations": { "org.opencontainers.image.title": "SHA256SUMS" } },
      { "digest": bundle_digest, "annotations": { "org.opencontainers.image.title": BUNDLE_ASSET } },
      { "digest": "md5:deadbeef", "annotations": { "org.opencontainers.image.title": super::PQC_SIG_ASSET } }
    ]
  });
  bad_digest_fetcher
    .files
    .insert(ghcr_token_url(), br#"{"token":"tok"}"#.to_vec());
  bad_digest_fetcher.files.insert(
    ghcr_manifest_url("v3.0.0"),
    serde_json::to_vec(&manifest_bad_pqc)?,
  );
  bad_digest_fetcher
    .files
    .insert(ghcr_blob_url(&sums_digest), sums);
  bad_digest_fetcher
    .files
    .insert(ghcr_blob_url(&bundle_digest), b"bundle".to_vec());
  assert_err_contains(
    super::run_self_update_with_policy(&runner, &RootEnv, &bad_digest_fetcher, &paths, &legacy_req)
      .await,
    "Invalid OCI layer digest",
  );
  runner.assert_drained();
  Ok(())
}
