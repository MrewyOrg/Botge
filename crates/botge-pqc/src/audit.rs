//! Hash-chained, hybrid-signed audit log for `botge-control` state transitions.
//!
//! Mirrors the fork-free audit-chain theorems in `pqc/proofs/lean/BotgePqcLean/Envelope.lean`:
//! every entry commits to `(prev_hash, seq, timestamp, state_hash, action)` via a domain-separated
//! SHA3-256 link frame and carries a hybrid Ed25519+ML-DSA-65 signature over that link hash.

use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};

use crate::{
  frame::{
    AUDIT_CHAIN_VERSION, AUDIT_DOMAIN, AUDIT_ENTRY_TAG, encode_frame, hex_encode_32, sha3_256,
  },
  sig::{HybridSignature, HybridSigningKey, PinnedTrustStore},
};

/// Domain context string bound to audit-chain entry signatures.
pub const AUDIT_ENTRY_CONTEXT: &[u8] = b"botge-pqc-audit-entry-v1";

/// Hexadecimal SHA3-256 zero anchor used as `prev_hash_hex` for the genesis entry.
pub const GENESIS_PREV_HASH_HEX: &str =
  "0000000000000000000000000000000000000000000000000000000000000000";

/// Single signed entry in a hash-chained `state.chain.json` audit log.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AuditEntry {
  /// Monotonically increasing sequence number starting at `0`.
  pub seq: u64,
  /// Unix timestamp (seconds) recorded when this entry was created.
  pub timestamp_unix: u64,
  /// Lowercase hex SHA3-256 link hash of the previous entry (or zeros for genesis).
  pub prev_hash_hex: String,
  /// Lowercase hex SHA3-256 digest of `state.json` bytes after the transition.
  pub state_hash_hex: String,
  /// Human-readable transition label (for example `genesis`, `deploy:botge`, `rollback:botge`).
  pub action: String,
  /// Lowercase hex SHA3-256 link hash over this entry's fields.
  pub entry_hash_hex: String,
  /// Hybrid signature over `entry_hash_hex` bytes.
  pub signature: HybridSignature,
}

/// Persistent hash-chained audit log verifying every `state.json` mutation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AuditChain {
  /// Audit chain schema version (must equal [`AUDIT_CHAIN_VERSION`]).
  pub version: u8,
  /// Ordered list of signed entries from genesis (`seq = 0`) to tip.
  pub entries: Vec<AuditEntry>,
}

/// Computes the lowercase hex SHA3-256 link hash for an audit entry header.
///
/// Mirrors `BotgePqcLean.Envelope.entryLinkHash`.
#[must_use]
pub fn entry_link_hash(
  seq: u64,
  prev_hash_hex: &str,
  state_hash_hex: &str,
  action: &str,
) -> String {
  let seq_bytes = seq.to_be_bytes();
  let frame = encode_frame(
    AUDIT_ENTRY_TAG,
    &[
      &seq_bytes,
      prev_hash_hex.as_bytes(),
      state_hash_hex.as_bytes(),
      action.as_bytes(),
    ],
  );
  hex_encode_32(&sha3_256(&frame))
}

/// Encodes the signed audit payload binding `entry_hash_hex` to `timestamp_unix`.
fn signed_audit_payload(entry_hash_hex: &str, timestamp_unix: u64) -> Vec<u8> {
  encode_frame(
    AUDIT_DOMAIN,
    &[entry_hash_hex.as_bytes(), &timestamp_unix.to_be_bytes()],
  )
}

impl AuditChain {
  /// Creates a new audit chain anchored at genesis (`seq = 0`) for `state_bytes`.
  #[must_use]
  pub fn init_genesis(state_bytes: &[u8], timestamp_unix: u64, signer: &HybridSigningKey) -> Self {
    let state_hash_hex = hex_encode_32(&sha3_256(state_bytes));
    let entry_hash_hex = entry_link_hash(0, GENESIS_PREV_HASH_HEX, &state_hash_hex, "genesis");
    let payload = signed_audit_payload(&entry_hash_hex, timestamp_unix);
    let signature = signer.sign(AUDIT_ENTRY_CONTEXT, &payload);
    Self {
      version: AUDIT_CHAIN_VERSION,
      entries: vec![AuditEntry {
        seq: 0,
        timestamp_unix,
        prev_hash_hex: GENESIS_PREV_HASH_HEX.to_owned(),
        state_hash_hex,
        action: "genesis".to_owned(),
        entry_hash_hex,
        signature,
      }],
    }
  }

  /// Appends a signed transition entry for `action` covering the new `state_bytes`.
  ///
  /// # Errors
  ///
  /// Returns an error if the chain version is unsupported, the chain is empty, or the sequence
  /// number overflows `u64::MAX`.
  pub fn append(
    &mut self,
    action: &str,
    state_bytes: &[u8],
    timestamp_unix: u64,
    signer: &HybridSigningKey,
  ) -> Result<AuditEntry> {
    ensure!(
      self.version == AUDIT_CHAIN_VERSION,
      "Unsupported audit chain version: {}",
      self.version
    );
    let tip = self
      .entries
      .last()
      .ok_or_else(|| anyhow::anyhow!("Cannot append to an empty audit chain."))?;
    let seq = tip
      .seq
      .checked_add(1)
      .ok_or_else(|| anyhow::anyhow!("Audit chain sequence number overflow."))?;
    let prev_hash_hex = tip.entry_hash_hex.clone();
    let state_hash_hex = hex_encode_32(&sha3_256(state_bytes));
    let entry_hash_hex = entry_link_hash(seq, &prev_hash_hex, &state_hash_hex, action);
    let payload = signed_audit_payload(&entry_hash_hex, timestamp_unix);
    let signature = signer.sign(AUDIT_ENTRY_CONTEXT, &payload);
    let entry = AuditEntry {
      seq,
      timestamp_unix,
      prev_hash_hex,
      state_hash_hex,
      action: action.to_owned(),
      entry_hash_hex,
      signature,
    };
    self.entries.push(entry.clone());
    Ok(entry)
  }

  /// Validates version, sequence continuity, link hashes, signatures, and tip state digest.
  ///
  /// # Errors
  ///
  /// Returns an error if the chain is empty, forked, truncated, tampered, signed by an
  /// untrusted/revoked key, or disagrees with `current_state_bytes`.
  pub fn verify(&self, current_state_bytes: &[u8], trust_store: &PinnedTrustStore) -> Result<()> {
    ensure!(
      self.version == AUDIT_CHAIN_VERSION,
      "Unsupported audit chain version: {}",
      self.version
    );
    ensure!(!self.entries.is_empty(), "Audit chain must not be empty.");
    let mut expected_prev = GENESIS_PREV_HASH_HEX;
    let mut tip_state_hash = "";
    for (idx, entry) in self.entries.iter().enumerate() {
      let expected_seq = idx as u64;
      ensure!(
        entry.seq == expected_seq,
        "Audit chain sequence mismatch at index {idx}: expected {expected_seq}, got {}.",
        entry.seq
      );
      ensure!(
        entry.prev_hash_hex == expected_prev,
        "Audit chain prev_hash mismatch at seq {}.",
        entry.seq
      );
      let computed_hash = entry_link_hash(
        entry.seq,
        &entry.prev_hash_hex,
        &entry.state_hash_hex,
        &entry.action,
      );
      ensure!(
        entry.entry_hash_hex == computed_hash,
        "Audit chain entry_hash mismatch at seq {}.",
        entry.seq
      );
      let payload = signed_audit_payload(&entry.entry_hash_hex, entry.timestamp_unix);
      let _key_id = trust_store.verify_pinned(AUDIT_ENTRY_CONTEXT, &payload, &entry.signature)?;
      expected_prev = &entry.entry_hash_hex;
      tip_state_hash = &entry.state_hash_hex;
    }

    let current_hash = hex_encode_32(&sha3_256(current_state_bytes));
    ensure!(
      tip_state_hash == current_hash,
      "Audit chain tip state hash ({tip_state_hash}) does not match current state.json ({current_hash})."
    );
    Ok(())
  }
}

#[cfg(test)]
#[path = "audit/tests.rs"]
mod tests;
