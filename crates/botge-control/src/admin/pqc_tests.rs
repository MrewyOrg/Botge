//! Unit tests for `botge-control` post-quantum key management, audit chains, and release signing.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use std::{fs, os::unix::fs::PermissionsExt as _};

use anyhow::Result;
use botge_pqc::{PinnedTrustStore, verify_release_sums};
use tempfile::tempdir;

use super::{
  AUDIT_PUBLIC_FILE, AUDIT_SECRET_FILE, PQC_BACKUP_MANIFEST_FILE, append_state_audit_if_enabled,
  audit_chain_path, audit_key_dir, load_kem_public_key, load_kem_secret_key,
  load_release_trust_store, load_signing_key, load_verifying_key, root_key_dir, run_audit_init,
  run_audit_verify, run_key_inspect, run_keygen, run_keygen_release, run_sign_release,
};
use crate::{InstanceName, compose::tests::MockRunner, config::InstanceConfig};

fn sample_config(root: &std::path::Path) -> Result<InstanceConfig> {
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.home_dir = root.join("home");
  cfg.app_dir = cfg.home_dir.join("botge");
  fs::create_dir_all(&cfg.app_dir)?;
  Ok(cfg)
}

#[tokio::test]
async fn keygen_inspect_and_overwrite_refusal() -> Result<()> {
  let dir = tempdir()?;
  let cfg_dir = dir.path().join("etc");
  let cfg = sample_config(dir.path())?;
  let runner = MockRunner::default();
  runner.push_ok(""); // chown -R app/.pqc

  let (kem_fp, sig_fp, audit_fp) = run_keygen(&runner, &cfg_dir, &cfg).await?;
  assert_eq!(kem_fp.len(), 64);
  assert_eq!(sig_fp.len(), 64);
  assert_eq!(audit_fp.len(), 64);
  runner.assert_drained();

  let root_dir = root_key_dir(&cfg_dir, &cfg.name);
  assert_eq!(fs::metadata(&root_dir)?.permissions().mode() & 0o777, 0o700);
  assert_eq!(
    fs::metadata(audit_key_dir(&cfg.app_dir).join(AUDIT_SECRET_FILE))?
      .permissions()
      .mode()
      & 0o777,
    0o600
  );
  assert!(root_dir.join(AUDIT_PUBLIC_FILE).is_file());

  let summary = run_key_inspect(&cfg_dir, &cfg)?;
  assert!(summary.contains(&kem_fp));
  assert!(summary.contains(&sig_fp));
  assert!(summary.contains(&audit_fp));

  // Missing public key files fail run_key_inspect cleanly.
  let empty_cfg_dir = dir.path().join("empty-etc");
  std::assert_matches!(run_key_inspect(&empty_cfg_dir, &cfg), Err(_));
  let partial_root = root_key_dir(&empty_cfg_dir, &cfg.name);
  fs::create_dir_all(&partial_root)?;
  fs::copy(
    root_dir.join(super::KEM_PUBLIC_FILE),
    partial_root.join(super::KEM_PUBLIC_FILE),
  )?;
  std::assert_matches!(run_key_inspect(&empty_cfg_dir, &cfg), Err(_));
  fs::copy(
    root_dir.join(super::SIG_PUBLIC_FILE),
    partial_root.join(super::SIG_PUBLIC_FILE),
  )?;
  std::assert_matches!(run_key_inspect(&empty_cfg_dir, &cfg), Err(_));

  // Bad-algorithm public keys fail run_key_inspect fingerprint/key_id calls individually.
  let bad_kem_dir = dir.path().join("bad-kem-etc");
  let bad_kem_root = root_key_dir(&bad_kem_dir, &cfg.name);
  fs::create_dir_all(&bad_kem_root)?;
  fs::write(
    bad_kem_root.join(super::KEM_PUBLIC_FILE),
    r#"{"algorithm":"bad","x25519_b64":"","mlkem768_b64":""}"#,
  )?;
  fs::write(
    bad_kem_root.join(super::SIG_PUBLIC_FILE),
    r#"{"algorithm":"bad","ed25519_b64":"","mldsa65_b64":""}"#,
  )?;
  fs::write(
    bad_kem_root.join(AUDIT_PUBLIC_FILE),
    r#"{"algorithm":"bad","ed25519_b64":"","mldsa65_b64":""}"#,
  )?;
  std::assert_matches!(run_key_inspect(&bad_kem_dir, &cfg), Err(_));
  fs::copy(
    root_dir.join(super::KEM_PUBLIC_FILE),
    bad_kem_root.join(super::KEM_PUBLIC_FILE),
  )?;
  std::assert_matches!(run_key_inspect(&bad_kem_dir, &cfg), Err(_));
  fs::copy(
    root_dir.join(super::SIG_PUBLIC_FILE),
    bad_kem_root.join(super::SIG_PUBLIC_FILE),
  )?;
  std::assert_matches!(run_key_inspect(&bad_kem_dir, &cfg), Err(_));

  // Refuses to overwrite existing keys.
  std::assert_matches!(run_keygen(&runner, &cfg_dir, &cfg).await, Err(_));
  std::assert_matches!(load_kem_public_key(&dir.path().join("missing")), Err(_));
  std::assert_matches!(load_kem_secret_key(&dir.path().join("missing")), Err(_));
  std::assert_matches!(load_signing_key(&dir.path().join("missing")), Err(_));
  std::assert_matches!(load_verifying_key(&dir.path().join("missing")), Err(_));
  let _ = PQC_BACKUP_MANIFEST_FILE;
  Ok(())
}

#[tokio::test]
async fn keygen_propagates_filesystem_and_chown_errors() -> Result<()> {
  let dir = tempdir()?;
  let cfg = sample_config(dir.path())?;
  let runner = MockRunner::default();

  // chown error propagates from run_keygen on a fresh instance app_dir.
  let chown_err_cfg = sample_config(&dir.path().join("chown-sub"))?;
  let chown_err_dir = dir.path().join("chown-err-etc");
  runner.push_err_code(1, "chown failed");
  std::assert_matches!(
    run_keygen(&runner, &chown_err_dir, &chown_err_cfg).await,
    Err(_)
  );
  // Directory in place of kem.public.json causes write_pretty_json to fail inside run_keygen.
  let ro_cfg = sample_config(&dir.path().join("ro-sub"))?;
  let ro_cfg_dir = dir.path().join("ro-etc");
  let ro_root = root_key_dir(&ro_cfg_dir, &ro_cfg.name);
  fs::create_dir_all(ro_root.join(super::KEM_PUBLIC_FILE))?;
  std::assert_matches!(run_keygen(&runner, &ro_cfg_dir, &ro_cfg).await, Err(_));
  fs::remove_dir(ro_root.join(super::KEM_PUBLIC_FILE))?;
  fs::remove_file(ro_root.join(super::KEM_SECRET_FILE))?;
  fs::remove_file(ro_root.join(super::SIG_SECRET_FILE))?;
  fs::create_dir_all(ro_root.join(super::SIG_PUBLIC_FILE))?;
  std::assert_matches!(run_keygen(&runner, &ro_cfg_dir, &ro_cfg).await, Err(_));
  fs::remove_dir(ro_root.join(super::SIG_PUBLIC_FILE))?;
  // Unwritable app_dir prevents creating app_dir/.pqc inside run_keygen.
  let app_ro_cfg = sample_config(&dir.path().join("ro-app-sub"))?;
  let app_ro_dir = dir.path().join("ro-app-etc");
  fs::set_permissions(&app_ro_cfg.app_dir, fs::Permissions::from_mode(0o555))?;
  let ro_res = run_keygen(&runner, &app_ro_dir, &app_ro_cfg).await;
  fs::set_permissions(&app_ro_cfg.app_dir, fs::Permissions::from_mode(0o700))?;
  std::assert_matches!(ro_res, Err(_));

  // Blocked config_dir and app_dir surface write errors.
  let file_cfg_dir = dir.path().join("cfg-is-file");
  fs::write(&file_cfg_dir, b"x")?;
  std::assert_matches!(run_keygen(&runner, &file_cfg_dir, &cfg).await, Err(_));
  let blocked_cfg_dir = dir.path().join("etc-blocked");
  let mut blocked_cfg = cfg.clone();
  blocked_cfg.app_dir = dir.path().join("app-is-file");
  fs::write(&blocked_cfg.app_dir, b"x")?;
  std::assert_matches!(
    run_keygen(&runner, &blocked_cfg_dir, &blocked_cfg).await,
    Err(_)
  );
  Ok(())
}

#[test]
fn release_keygen_sign_and_trust_store_loading() -> Result<()> {
  let dir = tempdir()?;
  let pub_path = dir.path().join("release.pub.json");
  let seed_path = dir.path().join("release.seed");
  let (key_id, fp) = run_keygen_release(&pub_path, Some(&seed_path))?;
  assert_eq!(fp.len(), 64);
  std::assert_matches!(run_keygen_release(&pub_path, None), Err(_));

  let pub_no_seed = dir.path().join("release2.pub.json");
  std::assert_matches!(run_keygen_release(&pub_no_seed, Some(&seed_path)), Err(_));

  let sums_path = dir.path().join("SHA256SUMS");
  let sig_path = dir.path().join("SHA256SUMS.pqc.sig");
  let sums = b"deadbeef  botge-control-linux-amd64\n";
  fs::write(&sums_path, sums)?;
  let seed = fs::read_to_string(&seed_path)?;
  assert_eq!(run_sign_release(&sums_path, &sig_path, &seed)?, key_id);

  // Default compiled store is empty.
  assert!(load_release_trust_store(None)?.is_empty());

  // Single verifying key JSON.
  let single_store = load_release_trust_store(Some(&pub_path))?;
  let release_sig = serde_json::from_str(&fs::read_to_string(&sig_path)?)?;
  assert_eq!(
    verify_release_sums(sums, &release_sig, &single_store)?.as_str(),
    key_id
  );

  // Full PinnedTrustStore JSON.
  let store_path = dir.path().join("trust.json");
  fs::write(&store_path, serde_json::to_string_pretty(&single_store)?)?;
  let loaded_store: PinnedTrustStore = load_release_trust_store(Some(&store_path))?;
  assert_eq!(loaded_store, single_store);

  // Malformed JSON and missing file rejected.
  let bad_path = dir.path().join("bad.json");
  fs::write(&bad_path, "{")?;
  std::assert_matches!(load_release_trust_store(Some(&bad_path)), Err(_));
  std::assert_matches!(
    load_release_trust_store(Some(&dir.path().join("missing.json"))),
    Err(_)
  );
  std::assert_matches!(
    run_sign_release(&dir.path().join("missing-sums"), &sig_path, &seed),
    Err(_)
  );
  std::assert_matches!(run_sign_release(&sums_path, &sig_path, "zz"), Err(_));
  std::assert_matches!(run_sign_release(&sums_path, dir.path(), &seed), Err(_));
  let blocker = dir.path().join("blocker");
  fs::write(&blocker, b"x")?;
  std::assert_matches!(run_keygen_release(&blocker.join("pub"), None), Err(_));
  std::assert_matches!(
    run_keygen_release(&dir.path().join("ok.pub"), Some(&blocker.join("seed"))),
    Err(_)
  );
  Ok(())
}

#[tokio::test]
async fn audit_init_append_verify_and_tamper_detection() -> Result<()> {
  let dir = tempdir()?;
  let cfg_dir = dir.path().join("etc");
  let cfg = sample_config(dir.path())?;
  let runner = MockRunner::default();
  runner.push_ok(""); // chown -R app/.pqc
  drop(run_keygen(&runner, &cfg_dir, &cfg).await?);

  // No-op when auditing has not been initialized.
  append_state_audit_if_enabled(&cfg.app_dir, "deploy:botge", 10)?;
  assert!(!audit_chain_path(&cfg.app_dir).exists());

  // Initialize genesis with missing state.json (hashed as empty bytes).
  runner.push_ok(""); // chown -R state.chain.json
  assert_eq!(run_audit_init(&runner, &cfg, 100).await?, 1);
  assert_eq!(run_audit_verify(&cfg_dir, &cfg)?, 1);
  // Refuses duplicate init.
  std::assert_matches!(run_audit_init(&runner, &cfg, 101).await, Err(_));

  // Save state.json and append transition entry.
  fs::write(
    cfg.app_dir.join("state.json"),
    r#"{"version":1,"services":{}}"#,
  )?;
  append_state_audit_if_enabled(&cfg.app_dir, "deploy:botge", 110)?;
  assert_eq!(run_audit_verify(&cfg_dir, &cfg)?, 2);

  // Modifying state.json without appending fails verification.
  fs::write(
    cfg.app_dir.join("state.json"),
    r#"{"version":1,"services":{"botge":{}}}"#,
  )?;
  std::assert_matches!(run_audit_verify(&cfg_dir, &cfg), Err(_));

  // Corrupt chain JSON fails both append and verify.
  fs::write(audit_chain_path(&cfg.app_dir), "{")?;
  std::assert_matches!(
    append_state_audit_if_enabled(&cfg.app_dir, "rollback:botge", 120),
    Err(_)
  );
  std::assert_matches!(run_audit_verify(&cfg_dir, &cfg), Err(_));
  // Unreadable state directory and missing chain/secret/key errors.
  fs::remove_file(audit_chain_path(&cfg.app_dir))?;
  std::assert_matches!(run_audit_verify(&cfg_dir, &cfg), Err(_));
  fs::remove_file(cfg.app_dir.join("state.json"))?;
  fs::create_dir_all(cfg.app_dir.join("state.json"))?;
  std::assert_matches!(run_audit_init(&runner, &cfg, 130).await, Err(_));
  fs::write(
    audit_chain_path(&cfg.app_dir),
    r#"{"version":1,"entries":[]}"#,
  )?;
  std::assert_matches!(
    append_state_audit_if_enabled(&cfg.app_dir, "deploy:botge", 131),
    Err(_)
  );
  fs::remove_dir(cfg.app_dir.join("state.json"))?;
  std::assert_matches!(
    append_state_audit_if_enabled(&cfg.app_dir, "deploy:botge", 132),
    Err(_)
  );
  // chown error and read-only app_dir propagate from run_audit_init.
  fs::remove_file(audit_chain_path(&cfg.app_dir))?;
  runner.push_err_code(1, "chown chain failed");
  std::assert_matches!(run_audit_init(&runner, &cfg, 133).await, Err(_));
  fs::remove_file(audit_chain_path(&cfg.app_dir))?;
  fs::set_permissions(&cfg.app_dir, fs::Permissions::from_mode(0o555))?;
  let ro_audit = run_audit_init(&runner, &cfg, 135).await;
  fs::set_permissions(&cfg.app_dir, fs::Permissions::from_mode(0o700))?;
  std::assert_matches!(ro_audit, Err(_));
  // Missing audit secret and pinned key errors (with valid chain JSON present).
  fs::write(
    audit_chain_path(&cfg.app_dir),
    r#"{"version":1,"entries":[]}"#,
  )?;
  std::assert_matches!(run_audit_verify(&dir.path().join("no-etc"), &cfg), Err(_));
  let bad_audit_dir = dir.path().join("bad-audit-etc");
  let bad_audit_root = root_key_dir(&bad_audit_dir, &cfg.name);
  fs::create_dir_all(&bad_audit_root)?;
  fs::write(
    bad_audit_root.join(AUDIT_PUBLIC_FILE),
    r#"{"algorithm":"bad","ed25519_b64":"","mldsa65_b64":""}"#,
  )?;
  std::assert_matches!(run_audit_verify(&bad_audit_dir, &cfg), Err(_));
  fs::create_dir_all(cfg.app_dir.join("state.json"))?;
  std::assert_matches!(run_audit_verify(&cfg_dir, &cfg), Err(_));
  fs::remove_file(audit_key_dir(&cfg.app_dir).join(AUDIT_SECRET_FILE))?;
  std::assert_matches!(
    append_state_audit_if_enabled(&cfg.app_dir, "deploy:botge", 133),
    Err(_)
  );
  fs::remove_file(audit_chain_path(&cfg.app_dir))?;
  std::assert_matches!(run_audit_init(&runner, &cfg, 134).await, Err(_));
  runner.assert_drained();
  Ok(())
}
