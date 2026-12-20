//! Tests for the hash-chained signed audit log.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use anyhow::Result;

use super::{AuditChain, GENESIS_PREV_HASH_HEX, entry_link_hash};
use crate::sig::{HYBRID_SIG_SEED_LEN, HybridSigningKey, PinnedTrustStore};

#[test]
fn entry_link_hash_is_deterministic_and_input_sensitive() {
  let a = entry_link_hash(0, GENESIS_PREV_HASH_HEX, "aa", "genesis");
  let b = entry_link_hash(0, GENESIS_PREV_HASH_HEX, "aa", "genesis");
  let c = entry_link_hash(1, GENESIS_PREV_HASH_HEX, "aa", "genesis");
  let d = entry_link_hash(0, GENESIS_PREV_HASH_HEX, "ab", "genesis");
  assert_eq!(a, b);
  assert_ne!(a, c);
  assert_ne!(a, d);
}

#[test]
fn genesis_append_and_verify_detect_all_tampering() -> Result<()> {
  let signer = HybridSigningKey::from_seed([0x7a_u8; HYBRID_SIG_SEED_LEN]);
  let mut store = PinnedTrustStore::single(signer.verifying_key())?;

  let s0 = br#"{"version":1,"services":{}}"#;
  let s1 = br#"{"version":1,"services":{"botge":{}}}"#;
  let s2 = br#"{"version":1,"services":{"botge":{"current":"a"}}}"#;

  let mut chain = AuditChain::init_genesis(s0, 1_700_000_000, &signer);
  chain.verify(s0, &store)?;
  drop(chain.append("deploy:botge", s1, 1_700_000_010, &signer)?);
  drop(chain.append("rollback:botge", s2, 1_700_000_020, &signer)?);
  chain.verify(s2, &store)?;

  // Mismatched current state.
  std::assert_matches!(chain.verify(s1, &store), Err(_));

  // Tampered timestamp breaks the signed payload check.
  let mut bad_ts = chain.clone();
  if let Some(entry) = bad_ts.entries.get_mut(1) {
    entry.timestamp_unix += 1;
  }
  std::assert_matches!(bad_ts.verify(s2, &store), Err(_));

  // Tampered state hash in middle entry.
  let mut bad_state = chain.clone();
  if let Some(entry) = bad_state.entries.get_mut(1) {
    entry.state_hash_hex = "ff".repeat(32);
  }
  std::assert_matches!(bad_state.verify(s2, &store), Err(_));

  // Tampered prev_hash link.
  let mut bad_prev = chain.clone();
  if let Some(entry) = bad_prev.entries.get_mut(2) {
    entry.prev_hash_hex = "00".repeat(32);
  }
  std::assert_matches!(bad_prev.verify(s2, &store), Err(_));

  // Skipped sequence number.
  let mut bad_seq = chain.clone();
  if let Some(entry) = bad_seq.entries.get_mut(1) {
    entry.seq = 9;
  }
  std::assert_matches!(bad_seq.verify(s2, &store), Err(_));

  // Deleted middle entry.
  let mut deleted = chain.clone();
  drop(deleted.entries.remove(1));
  std::assert_matches!(deleted.verify(s2, &store), Err(_));

  // Unsupported version on both append and verify.
  let mut bad_ver = chain.clone();
  bad_ver.version = 2;
  std::assert_matches!(bad_ver.append("x", s0, 1, &signer), Err(_));
  std::assert_matches!(bad_ver.verify(s2, &store), Err(_));

  // Sequence number overflow rejected on append.
  let mut maxed = chain.clone();
  if let Some(last) = maxed.entries.last_mut() {
    last.seq = u64::MAX;
  }
  std::assert_matches!(maxed.append("x", s0, 1, &signer), Err(_));

  // Empty chain append and verify.
  let mut empty = AuditChain {
    version: 1,
    entries: Vec::new(),
  };
  std::assert_matches!(empty.append("x", s0, 1, &signer), Err(_));
  std::assert_matches!(empty.verify(s0, &store), Err(_));

  // Revoked signing key.
  if let Some(entry) = store.keys.first_mut() {
    entry.revoked = true;
  }
  std::assert_matches!(chain.verify(s2, &store), Err(_));
  Ok(())
}
