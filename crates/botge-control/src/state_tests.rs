//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use std::{fs, os::unix::fs::PermissionsExt as _, path::Path};

use anyhow::Result;
use tempfile::tempdir;

use super::{ControlState, HistoryEntry, STATE_FILE_MODE};
use crate::{DeployService, ImageDigest, ImageRef, compose::tests::assert_err_contains};

fn sample_ref(service: DeployService, hex_char: char) -> Result<ImageRef> {
  let digest = ImageDigest::parse(&format!("sha256:{}", hex_char.to_string().repeat(64)))?;
  Ok(ImageRef::from_service_digest(service, &digest))
}

#[test]
fn load_missing_returns_default_and_rejects_bad_version() -> Result<()> {
  let dir = tempdir()?;
  let missing = dir.path().join("state.json");
  let loaded = ControlState::load(&missing)?;
  assert_eq!(loaded, ControlState::default());

  let bad_version = dir.path().join("bad.json");
  fs::write(&bad_version, r#"{"version":99,"services":{}}"#)?;
  assert_err_contains(
    ControlState::load(&bad_version),
    "Unsupported state.json version: 99",
  );

  let corrupt = dir.path().join("corrupt.json");
  fs::write(&corrupt, "{not-json")?;
  assert_err_contains(ControlState::load(&corrupt), "Failed to parse state file");

  assert_err_contains(ControlState::load(dir.path()), "read state file");
  Ok(())
}

#[test]
fn record_deploy_deduplicates_trims_and_persists_with_0600_mode() -> Result<()> {
  let dir = tempdir()?;
  let path = dir.path().join("app").join("state.json");
  let mut state = ControlState::default();
  assert_eq!(state.previous_digest(DeployService::Botge), None);

  let ref_a = sample_ref(DeployService::Botge, 'a')?;
  let ref_b = sample_ref(DeployService::Botge, 'b')?;
  let ref_c = sample_ref(DeployService::Botge, 'c')?;

  state.record_deploy(
    DeployService::Botge,
    HistoryEntry {
      image: ref_a.clone(),
      deployed_at_unix: 100,
      peer_uid: Some(1000),
      peer_pid: Some(42),
    },
    2,
  );
  assert_eq!(state.previous_digest(DeployService::Botge), None);

  state.record_deploy(
    DeployService::Botge,
    HistoryEntry {
      image: ref_b.clone(),
      deployed_at_unix: 200,
      peer_uid: None,
      peer_pid: None,
    },
    2,
  );
  assert_eq!(state.current(DeployService::Botge), Some(&ref_b));
  assert_eq!(state.previous_digest(DeployService::Botge), Some(&ref_a));

  state.record_deploy(
    DeployService::Botge,
    HistoryEntry {
      image: ref_c.clone(),
      deployed_at_unix: 300,
      peer_uid: Some(1001),
      peer_pid: None,
    },
    2,
  );
  assert_eq!(state.current(DeployService::Botge), Some(&ref_c));
  assert_eq!(state.previous_digest(DeployService::Botge), Some(&ref_b));

  let protected = state.protected_images();
  assert!(protected.contains(&ref_c));
  assert!(protected.contains(&ref_b));
  assert!(!protected.contains(&ref_a));

  // Service entry with `current: None` is skipped in protected_images().
  state
    .services
    .insert(DeployService::Chemistry, super::ServiceState::default());
  assert_eq!(state.protected_images().len(), protected.len());

  state.save_atomic(&path)?;
  let mode = fs::metadata(&path)?.permissions().mode() & 0o777;
  assert_eq!(mode, STATE_FILE_MODE);

  let reloaded = ControlState::load(&path)?;
  assert_eq!(reloaded, state);

  assert_err_contains(state.save_atomic(Path::new("")), "parent");
  assert_err_contains(state.save_atomic(dir.path()), "Failed to persist");
  assert_err_contains(
    state.save_atomic(&path.join("under-file.json")),
    "Failed to create parent directory",
  );

  state.record_deploy(
    DeployService::Quantum,
    HistoryEntry {
      image: sample_ref(DeployService::Quantum, 'd')?,
      deployed_at_unix: 400,
      peer_uid: None,
      peer_pid: None,
    },
    0,
  );
  let quantum_history = state
    .services
    .get(&DeployService::Quantum)
    .map(|entry| entry.history.len());
  assert_eq!(quantum_history, Some(0));
  Ok(())
}

#[test]
fn rollback_pins_without_reordering_and_steps_back_through_history() -> Result<()> {
  let [ref_a, ref_b, ref_c] = [
    sample_ref(DeployService::Botge, 'a')?,
    sample_ref(DeployService::Botge, 'b')?,
    sample_ref(DeployService::Botge, 'c')?,
  ];
  let mut state = ControlState::default();
  assert!(!state.in_history(DeployService::Botge, &ref_a));
  for (at, image) in [(1, &ref_a), (2, &ref_b), (3, &ref_c)] {
    state.record_deploy(
      DeployService::Botge,
      HistoryEntry {
        image: image.clone(),
        deployed_at_unix: at,
        peer_uid: None,
        peer_pid: None,
      },
      5,
    );
  }
  assert!(state.in_history(DeployService::Botge, &ref_a));
  assert!(!state.in_history(DeployService::Quantum, &ref_a));

  state.set_current(DeployService::Botge, ref_b.clone());
  assert_eq!(state.previous_digest(DeployService::Botge), Some(&ref_a));
  state.set_current(DeployService::Botge, ref_a.clone());
  assert_eq!(state.previous_digest(DeployService::Botge), None);

  // A deploy after a rollback steps back to the image that ran before it, then further back,
  // and only then to the images the operator rolled away from.
  let [ref_d, ref_e] = [
    sample_ref(DeployService::Botge, 'd')?,
    sample_ref(DeployService::Botge, 'e')?,
  ];
  state.set_current(DeployService::Botge, ref_b.clone());
  let deploy = |state: &mut ControlState, image: &ImageRef| {
    state.record_deploy(
      DeployService::Botge,
      HistoryEntry {
        image: image.clone(),
        deployed_at_unix: 4,
        peer_uid: None,
        peer_pid: None,
      },
      5,
    );
  };
  deploy(&mut state, &ref_d);
  let order = |state: &ControlState| -> Vec<ImageRef> {
    state
      .services
      .get(&DeployService::Botge)
      .map_or_else(Vec::new, |service| {
        service
          .history
          .iter()
          .map(|entry| entry.image.clone())
          .collect()
      })
  };
  assert_eq!(
    order(&state),
    [&ref_d, &ref_b, &ref_a, &ref_c].map(Clone::clone)
  );
  assert_eq!(state.previous_digest(DeployService::Botge), Some(&ref_b));

  // Redeploying the pinned image after a rollback steps back to an older image, not a newer one.
  state.set_current(DeployService::Botge, ref_b.clone());
  deploy(&mut state, &ref_b);
  assert_eq!(
    order(&state),
    [&ref_b, &ref_a, &ref_c, &ref_d].map(Clone::clone)
  );
  assert_eq!(state.previous_digest(DeployService::Botge), Some(&ref_a));
  deploy(&mut state, &ref_e);
  assert_eq!(state.previous_digest(DeployService::Botge), Some(&ref_b));

  // A current image missing from history falls back to the newest history entry.
  let stray = sample_ref(DeployService::Botge, 'f')?;
  state.set_current(DeployService::Botge, stray);
  assert_eq!(state.previous_digest(DeployService::Botge), Some(&ref_e));
  Ok(())
}
