//! Randomized Rust-to-Lean conformance tests for `botge-control`.
//!
//! Generates random operation traces over deploy, rollback, audit-chain init, and PQC self-update
//! policy checks, executes them against the real `ControlEngine`, `state.json`, `state.chain.json`,
//! `admin::update` manifest digest validation, and `verify_pqc_release_signature`, and prints
//! `RANDOM-CONTROL:` lines replayed by `lake exe control_traces`.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Conformance tests propagate Result and use assertions"
)]

use std::{collections::BTreeSet, fs, sync::LazyLock};

use anyhow::Result;
use botge_pqc::{HybridSigningKey, PinnedKeyEntry, PinnedTrustStore, sign_release_sums};
use proptest::{
  prelude::*,
  test_runner::{Config, TestRunner},
};
use tempfile::tempdir;

use crate::{
  DeployService, ImageDigest, ImageRef, InstanceName,
  admin::{
    pqc,
    update::{
      LegacyUnsignedPolicy, PQC_SIG_ASSET, PqcUpdatePolicy, check_pqc_sig_layer_digest,
      verify_pqc_release_signature,
    },
  },
  compose::{ControlEngine, PeerInfo, tests::MockRunner},
  config::InstanceConfig,
  protocol::{Operation, ResultStatus, ServerMessage},
  runner::SysEnv,
  state::ControlState,
};

/// Rollback retention used across all conformance traces (matches `SystemState.empty 3`).
const RETENTION: usize = 3;

/// Maximum number of operations per random trace.
const TRACE_STEPS: usize = 14;

/// Number of random traces executed per run.
const TRACE_CASES: u32 = 32;

/// Fixed sample `SHA256SUMS` bytes for update-policy checks.
const SAMPLE_SUMS: &[u8] = b"deadbeef  botge-control-linux-amd64\n";

/// Precomputed deterministic hybrid keypair and serialized signatures for fast policy replay.
struct PolicyFixtures {
  /// Non-empty trust store pinning `active_key`.
  active_store: PinnedTrustStore,
  /// JSON-encoded valid signature over [`SAMPLE_SUMS`].
  valid_sig_json: Vec<u8>,
  /// JSON-encoded signature with a corrupted Ed25519 component.
  invalid_sig_json: Vec<u8>,
}

/// Lazily initialized deterministic signing fixture reused across traces.
static POLICY_FIXTURES: LazyLock<PolicyFixtures> = LazyLock::new(|| {
  let sk = HybridSigningKey::from_seed([0x42_u8; 64]);
  let vk = sk.verifying_key();
  let key_id = vk.key_id().unwrap_or_else(|_| sk.key_id());
  let active_store = PinnedTrustStore {
    keys: vec![PinnedKeyEntry {
      key_id,
      verifying_key: vk,
      revoked: false,
    }],
  };
  let valid = sign_release_sums(SAMPLE_SUMS, &sk);
  let valid_sig_json = serde_json::to_vec(&valid).unwrap_or_default();
  let mut invalid = valid;
  invalid.signature.ed25519_sig_b64 = "AAAA".to_owned();
  let invalid_sig_json = serde_json::to_vec(&invalid).unwrap_or_default();
  PolicyFixtures {
    active_store,
    valid_sig_json,
    invalid_sig_json,
  }
});

/// Fixed timestamp environment for deterministic `ControlEngine` runs.
#[derive(Debug, Clone, Copy)]
struct FixedEnv;

impl SysEnv for FixedEnv {
  fn effective_uid(&self) -> impl Future<Output = Result<u32>> {
    std::future::ready(Ok(1000))
  }

  fn os_release(&self) -> impl Future<Output = Result<crate::runner::OsRelease>> {
    std::future::ready(Ok(crate::runner::OsRelease {
      id: "ubuntu".to_owned(),
      version_id: "24.04".to_owned(),
      version_codename: "noble".to_owned(),
    }))
  }

  fn now_unix(&self) -> u64 {
    1_700_000_000
  }
}

/// Legacy-unsigned policy choice matching `BotgeCoreLean.ControlState.LegacyPolicy`.
#[derive(Debug, Clone, Copy)]
enum LegacyChoice {
  /// Reject unsigned releases when trust store is non-empty.
  Reject,
  /// Allow unsigned releases during rollout migration.
  Allow,
}

/// Signature layer state matching `BotgeCoreLean.ControlState.SigAsset`.
#[derive(Debug, Clone, Copy)]
enum SigAssetChoice {
  /// No `SHA256SUMS.pqc.sig` layer in the manifest.
  Absent,
  /// Present layer with a non-`sha256:` digest.
  MalformedDigest,
  /// Present layer with a valid hybrid signature.
  Valid,
  /// Present layer with an invalid signature.
  Invalid,
}

/// Random conformance operation matching `BotgeCoreLean.ControlConformance.Op`.
#[derive(Debug, Clone, Copy)]
enum ControlOp {
  /// Deploy a service with optional explicit image ID.
  Deploy {
    service: u8,
    explicit: Option<u8>,
    deploy_ok: bool,
    audit_ok: bool,
  },
  /// Roll back a service with optional explicit image ID.
  Rollback {
    service: u8,
    explicit: Option<u8>,
    deploy_ok: bool,
    audit_ok: bool,
  },
  /// Initialize `state.chain.json` anchored at the current `state.json`.
  AuditInit,
  /// Evaluate the OCI manifest + PQC release-signature verification policy.
  UpdatePolicy {
    trust_store_empty: bool,
    legacy: LegacyChoice,
    asset: SigAssetChoice,
  },
}

/// Maps service ID `0`/`1` to `DeployService`.
const fn service_for(id: u8) -> DeployService {
  if id == 0 {
    DeployService::Botge
  } else {
    DeployService::Quantum
  }
}

/// Maps image ID `0..=4` to a deterministic valid `ImageDigest`.
fn digest_for(img: u8) -> Result<ImageDigest> {
  let ch = match img {
    0 => '0',
    1 => '1',
    2 => '2',
    3 => '3',
    _ => '4',
  };
  ImageDigest::parse(&format!("sha256:{}", ch.to_string().repeat(64)))
}

/// Recovers the image ID (`0..=4`) from an `ImageRef`.
fn image_id(image: &ImageRef) -> Result<u8> {
  let last = image
    .as_str()
    .as_bytes()
    .last()
    .copied()
    .ok_or_else(|| anyhow::anyhow!("empty image ref"))?;
  match last {
    b'0' => Ok(0),
    b'1' => Ok(1),
    b'2' => Ok(2),
    b'3' => Ok(3),
    b'4' => Ok(4),
    other => anyhow::bail!("unexpected digest char: {other}"),
  }
}

/// Encodes an optional image ID matching `ControlConformance.fmtOptNat`.
fn fmt_opt_u8(opt: Option<u8>) -> String {
  opt.map_or_else(|| "-".to_owned(), |n| n.to_string())
}

/// Formats a single `ControlOp` in the exact syntax expected by `lake exe control_traces`.
fn fmt_op(op: ControlOp) -> String {
  match op {
    ControlOp::Deploy {
      service,
      explicit,
      deploy_ok,
      audit_ok,
    } => format!(
      "D {service} {} {} {}",
      fmt_opt_u8(explicit),
      u8::from(deploy_ok),
      u8::from(audit_ok)
    ),
    ControlOp::Rollback {
      service,
      explicit,
      deploy_ok,
      audit_ok,
    } => format!(
      "R {service} {} {} {}",
      fmt_opt_u8(explicit),
      u8::from(deploy_ok),
      u8::from(audit_ok)
    ),
    ControlOp::AuditInit => "I".to_owned(),
    ControlOp::UpdatePolicy {
      trust_store_empty,
      legacy,
      asset,
    } => {
      let l = match legacy {
        LegacyChoice::Reject => 'R',
        LegacyChoice::Allow => 'A',
      };
      let a = match asset {
        SigAssetChoice::Absent => 'N',
        SigAssetChoice::MalformedDigest => 'M',
        SigAssetChoice::Valid => 'V',
        SigAssetChoice::Invalid => 'B',
      };
      format!("U {} {l} {a}", u8::from(trust_store_empty))
    }
  }
}

/// Builds a `proptest` strategy producing realistic control-plane operations.
fn op_strategy() -> impl Strategy<Value = ControlOp> {
  prop_oneof![
    4 => (0_u8..=1, proptest::option::of(0_u8..=4), any::<bool>(), any::<bool>()).prop_map(
      |(service, explicit, deploy_ok, audit_ok)| ControlOp::Deploy {
        service,
        explicit,
        deploy_ok,
        audit_ok,
      }
    ),
    4 => (0_u8..=1, proptest::option::of(0_u8..=4), any::<bool>(), any::<bool>()).prop_map(
      |(service, explicit, deploy_ok, audit_ok)| ControlOp::Rollback {
        service,
        explicit,
        deploy_ok,
        audit_ok,
      }
    ),
    1 => Just(ControlOp::AuditInit),
    3 => (
      any::<bool>(),
      prop_oneof![Just(LegacyChoice::Reject), Just(LegacyChoice::Allow)],
      prop_oneof![
        Just(SigAssetChoice::Absent),
        Just(SigAssetChoice::MalformedDigest),
        Just(SigAssetChoice::Valid),
        Just(SigAssetChoice::Invalid),
      ],
    )
      .prop_map(|(trust_store_empty, legacy, asset)| ControlOp::UpdatePolicy {
        trust_store_empty,
        legacy,
        asset,
      }),
  ]
}

/// Extracts `(status, message)` from a terminal `ServerMessage::Result`.
fn result_of(msg: &ServerMessage) -> Result<(ResultStatus, String)> {
  match msg {
    ServerMessage::Result {
      status, message, ..
    } => Ok((*status, message.clone())),
    other => anyhow::bail!("expected Result message, got {other:?}"),
  }
}

/// Encodes one service's current, history, `previous_digest`, and sorted protected IDs.
fn fmt_service(state: &ControlState, service_id: u8) -> Result<String> {
  let svc = service_for(service_id);
  let cur = match state.current(svc) {
    Some(img) => Some(image_id(img)?),
    None => None,
  };
  let mut hist = Vec::new();
  if let Some(svc_state) = state.services.get(&svc) {
    for entry in &svc_state.history {
      hist.push(image_id(&entry.image)?.to_string());
    }
  }
  let prev = match state.previous_digest(svc) {
    Some(img) => Some(image_id(img)?),
    None => None,
  };
  let repo_prefix = format!("{}@", svc.repository());
  let mut prot_set = BTreeSet::new();
  for img in state.protected_images() {
    if img.as_str().starts_with(&repo_prefix) {
      prot_set.insert(image_id(&img)?);
    }
  }
  let prot: Vec<String> = prot_set.into_iter().map(|id| id.to_string()).collect();
  Ok(format!(
    "s{service_id}={}:{}:p={}:P={}",
    fmt_opt_u8(cur),
    hist.join("."),
    fmt_opt_u8(prev),
    prot.join(".")
  ))
}

/// Formats the complete system snapshot matching `ControlConformance.fmtSystem`.
fn fmt_system(state: &ControlState, audit_len: Option<usize>) -> Result<String> {
  let audit = audit_len.map_or_else(|| "none".to_owned(), |n| n.to_string());
  Ok(format!(
    "{}|{}|a={audit}",
    fmt_service(state, 0)?,
    fmt_service(state, 1)?
  ))
}

/// Evaluates the real manifest-layer check + `verify_pqc_release_signature`.
fn run_update_policy(
  trust_store_empty: bool,
  legacy: LegacyChoice,
  asset: SigAssetChoice,
) -> &'static str {
  let layer_json = match asset {
    SigAssetChoice::Absent => serde_json::json!({ "layers": [] }),
    SigAssetChoice::MalformedDigest => serde_json::json!({
      "layers": [{
        "digest": "md5:deadbeef",
        "annotations": { "org.opencontainers.image.title": PQC_SIG_ASSET }
      }]
    }),
    SigAssetChoice::Valid | SigAssetChoice::Invalid => serde_json::json!({
      "layers": [{
        "digest": format!("sha256:{}", "a".repeat(64)),
        "annotations": { "org.opencontainers.image.title": PQC_SIG_ASSET }
      }]
    }),
  };
  let manifest_bytes = serde_json::to_vec(&layer_json).unwrap_or_default();
  let Ok(digest_opt) = check_pqc_sig_layer_digest(&manifest_bytes) else {
    return "RejectMalformed";
  };
  let sig_bytes = match (digest_opt, asset) {
    (None, _) => None,
    (Some(_), SigAssetChoice::Valid) => Some(POLICY_FIXTURES.valid_sig_json.as_slice()),
    (Some(_), _) => Some(POLICY_FIXTURES.invalid_sig_json.as_slice()),
  };
  let policy = PqcUpdatePolicy {
    trust_store: if trust_store_empty {
      PinnedTrustStore::default()
    } else {
      POLICY_FIXTURES.active_store.clone()
    },
    legacy_unsigned: match legacy {
      LegacyChoice::Reject => LegacyUnsignedPolicy::Reject,
      LegacyChoice::Allow => LegacyUnsignedPolicy::Allow,
    },
  };
  match verify_pqc_release_signature(SAMPLE_SUMS, sig_bytes, &policy) {
    Ok(()) => "Accept",
    Err(err) if err.to_string().contains("missing") => "RejectMissing",
    Err(_) => "RejectInvalid",
  }
}

/// Queues mock Compose/Docker outputs for a deploy or rollback attempt.
fn queue_deploy_mock(
  runner: &MockRunner,
  service: DeployService,
  target: &ImageRef,
  previous: Option<&ImageRef>,
  deploy_ok: bool,
) {
  let svc_name = service.compose_service();
  runner.push_ok(format!(
    r#"{{"services":{{"{svc_name}":{{"image":"{target}"}}}}}}"#
  ));
  if deploy_ok {
    runner.push_ok(""); // docker compose up --wait
    runner.push_ok("cid\n"); // docker compose ps -q
    runner.push_ok(format!("{target}\nhealthy\n")); // docker inspect
  } else {
    runner.push_err_code(1, "compose up failed");
    if let Some(prev) = previous {
      runner.push_ok(format!(
        r#"{{"services":{{"{svc_name}":{{"image":"{prev}"}}}}}}"#
      ));
      runner.push_ok(""); // auto_rollback up --wait
      runner.push_ok("cid\n");
      runner.push_ok(format!("{prev}\nhealthy\n"));
    }
  }
}

/// Predicts whether `ControlEngine::exec_deploy`/`exec_rollback` resolves a target image.
fn resolve_expected_target(
  state: &ControlState,
  service: DeployService,
  explicit: Option<u8>,
  is_deploy: bool,
) -> Result<Option<ImageRef>> {
  if is_deploy {
    return match explicit {
      Some(img) => Ok(Some(ImageRef::from_service_digest(
        service,
        &digest_for(img)?,
      ))),
      None => Ok(state.current(service).cloned()),
    };
  }
  match explicit {
    Some(img) => {
      let target = ImageRef::from_service_digest(service, &digest_for(img)?);
      Ok(state.in_history(service, &target).then_some(target))
    }
    None => Ok(state.previous_digest(service).cloned()),
  }
}

/// Executes one deploy or rollback step against `engine` and verifies audit atomicity.
async fn execute_state_op(
  engine: &ControlEngine<MockRunner, FixedEnv>,
  runner: &MockRunner,
  cfg_dir: &std::path::Path,
  cfg: &InstanceConfig,
  op: ControlOp,
) -> Result<&'static str> {
  let (is_deploy, svc_id, explicit, deploy_ok, audit_ok) = match op {
    ControlOp::Deploy {
      service,
      explicit,
      deploy_ok,
      audit_ok,
    } => (true, service, explicit, deploy_ok, audit_ok),
    ControlOp::Rollback {
      service,
      explicit,
      deploy_ok,
      audit_ok,
    } => (false, service, explicit, deploy_ok, audit_ok),
    _ => anyhow::bail!("expected deploy or rollback op"),
  };
  let service = service_for(svc_id);
  let state_before_bytes = fs::read(cfg.app_dir.join("state.json")).ok();
  let state_before = ControlState::load(&cfg.app_dir.join("state.json"))?;
  let expected_target = resolve_expected_target(&state_before, service, explicit, is_deploy)?;

  if is_deploy && service == DeployService::Quantum {
    runner.push_ok("botge\nquantum\n"); // exec_deploy checks service_configured before target lookup
  }
  if let Some(target) = &expected_target {
    let previous = state_before
      .current(service)
      .filter(|current| *current != target);
    queue_deploy_mock(runner, service, target, previous, deploy_ok);
  }

  let chain_path = pqc::audit_chain_path(&cfg.app_dir);
  let saved_chain = if deploy_ok && expected_target.is_some() && !audit_ok && chain_path.exists() {
    let prev = fs::read(&chain_path)?;
    fs::write(&chain_path, b"{")?;
    Some(prev)
  } else {
    None
  };

  let explicit_digest = match explicit {
    Some(img) => Some(digest_for(img)?),
    None => None,
  };
  let operation = if is_deploy {
    Operation::Deploy {
      service,
      digest: explicit_digest,
    }
  } else {
    Operation::Rollback {
      service,
      digest: explicit_digest,
    }
  };
  let mut sink = Vec::new();
  let (status, msg) = result_of(
    &engine
      .execute(&operation, PeerInfo::default(), &mut sink)
      .await,
  )?;

  if let Some(prev_chain) = saved_chain {
    fs::write(&chain_path, prev_chain)?;
  }
  let outcome = match status {
    ResultStatus::Ok => "Ok",
    ResultStatus::Denied => "Denied",
    ResultStatus::Error if msg.contains("audit chain") || msg.contains("Audit chain") => {
      assert_eq!(
        fs::read(cfg.app_dir.join("state.json")).ok(),
        state_before_bytes,
        "audit failure must not mutate state.json"
      );
      "AuditFailed"
    }
    ResultStatus::Error => "DeployFailed",
    ResultStatus::Busy => anyhow::bail!("unexpected Busy status in conformance replay"),
  };
  if chain_path.exists() {
    let _len = pqc::run_audit_verify(cfg_dir, cfg)?;
  }
  runner.assert_drained();
  Ok(outcome)
}

/// Replays one generated trace against real `botge-control` state, audit, and update-policy code.
async fn replay_trace(trace: &[ControlOp]) -> Result<(String, String)> {
  let dir = tempdir()?;
  let cfg_dir = dir.path().join("etc");
  let mut cfg = InstanceConfig::for_new(InstanceName::parse("botge")?, 2000, vec![]);
  cfg.home_dir = dir.path().join("home");
  cfg.app_dir = cfg.home_dir.join("botge");
  cfg.rollback_retention = RETENTION;
  fs::create_dir_all(&cfg.app_dir)?;

  let runner = MockRunner::default();
  runner.push_ok(""); // chown -R app/.pqc
  drop(pqc::run_keygen(&runner, &cfg_dir, &cfg).await?);
  let engine = ControlEngine::new(cfg.clone(), runner.clone(), FixedEnv);

  let mut steps = Vec::with_capacity(trace.len());
  let mut outcomes = Vec::with_capacity(trace.len());
  let chain_path = pqc::audit_chain_path(&cfg.app_dir);

  for &op in trace {
    steps.push(fmt_op(op));
    let outcome = match op {
      ControlOp::Deploy { .. } | ControlOp::Rollback { .. } => {
        execute_state_op(&engine, &runner, &cfg_dir, &cfg, op).await?
      }
      ControlOp::AuditInit => {
        if chain_path.exists() {
          anyhow::ensure!(
            pqc::run_audit_init(&runner, &cfg, 1_700_000_000)
              .await
              .is_err()
          );
          "AlreadyInit"
        } else {
          runner.push_ok(""); // chown -R state.chain.json
          let _len = pqc::run_audit_init(&runner, &cfg, 1_700_000_000).await?;
          "Ok"
        }
      }
      ControlOp::UpdatePolicy {
        trust_store_empty,
        legacy,
        asset,
      } => run_update_policy(trust_store_empty, legacy, asset),
    };
    let state = ControlState::load(&cfg.app_dir.join("state.json"))?;
    let audit_len = if chain_path.exists() {
      Some(pqc::run_audit_verify(&cfg_dir, &cfg)?)
    } else {
      None
    };
    outcomes.push(format!("{outcome}|{}", fmt_system(&state, audit_len)?));
  }
  Ok((steps.join(","), outcomes.join(";")))
}

/// Runs random control-plane traces against real `ControlEngine`, `state.json`,
/// `state.chain.json`, and update-policy checks, printing `RANDOM-CONTROL:` lines for Lean replay.
#[test]
fn conformance_random_control_traces_match_lean_specification() -> Result<()> {
  let runtime = tokio::runtime::Builder::new_current_thread()
    .enable_all()
    .build()?;
  let mut runner = TestRunner::new(Config {
    cases: TRACE_CASES,
    failure_persistence: None,
    ..Config::default()
  });
  runner
    .run(
      &proptest::collection::vec(op_strategy(), 1..=TRACE_STEPS),
      |trace| {
        let (steps, outcomes) = runtime
          .block_on(replay_trace(&trace))
          .map_err(|err| TestCaseError::fail(err.to_string()))?;
        println!("RANDOM-CONTROL: {steps} => {outcomes}");
        Ok(())
      },
    )
    .map_err(|failure| anyhow::anyhow!("{failure}"))
}
