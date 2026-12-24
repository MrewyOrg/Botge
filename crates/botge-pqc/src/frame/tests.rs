//! Tests for domain-separated framing, Merkle folding, and `spec.json` constant parity.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use anyhow::{Context as _, Result};
use serde_json::Value;

use super::{
  AUDIT_CHAIN_VERSION, AUDIT_DOMAIN, AUDIT_ENTRY_TAG, CHUNK_AAD_TAG, CHUNK_SIZE_BYTES,
  ENVELOPE_VERSION, KEM_DOMAIN, MERKLE_LEAF_PREFIX, MERKLE_NODE_PREFIX, SIG_DOMAIN, chunk_aad,
  encode_frame, hex_decode_32, hex_encode_32, merkle_fold, merkle_leaf_hash, merkle_node_hash,
  sha3_256,
};

const SPEC_JSON: &str = include_str!("../../../../pqc/proofs/spec.json");

#[test]
fn protocol_constants_match_certified_spec_json() -> Result<()> {
  let spec: Value = serde_json::from_str(SPEC_JSON)?;
  let proto = spec.get("protocol").context("missing protocol object")?;
  assert_eq!(
    proto.get("chunk_size_bytes").and_then(Value::as_u64),
    Some(CHUNK_SIZE_BYTES as u64)
  );
  assert_eq!(
    proto.get("envelope_version").and_then(Value::as_u64),
    Some(u64::from(ENVELOPE_VERSION))
  );
  assert_eq!(
    proto.get("audit_chain_version").and_then(Value::as_u64),
    Some(u64::from(AUDIT_CHAIN_VERSION))
  );
  assert_eq!(
    proto.get("kem_domain").and_then(Value::as_str),
    Some(std::str::from_utf8(KEM_DOMAIN)?)
  );
  assert_eq!(
    proto.get("sig_domain").and_then(Value::as_str),
    Some(std::str::from_utf8(SIG_DOMAIN)?)
  );
  assert_eq!(
    proto.get("audit_domain").and_then(Value::as_str),
    Some(std::str::from_utf8(AUDIT_DOMAIN)?)
  );
  assert_eq!(
    proto.get("merkle_leaf_prefix").and_then(Value::as_u64),
    Some(u64::from(MERKLE_LEAF_PREFIX))
  );
  assert_eq!(
    proto.get("merkle_node_prefix").and_then(Value::as_u64),
    Some(u64::from(MERKLE_NODE_PREFIX))
  );
  assert_eq!(CHUNK_AAD_TAG, b"PQC1");
  assert_eq!(AUDIT_ENTRY_TAG, b"AUD1");
  Ok(())
}

#[test]
fn encode_frame_is_unambiguous_across_field_boundaries() {
  let left = encode_frame(KEM_DOMAIN, &[b"ab", b"c"]);
  let right = encode_frame(KEM_DOMAIN, &[b"a", b"bc"]);
  assert_ne!(left, right);
  let other_domain = encode_frame(SIG_DOMAIN, &[b"ab", b"c"]);
  assert_ne!(left, other_domain);
}

#[test]
fn chunk_aad_distinguishes_header_index_finality_and_length() {
  let h0 = [0x01_u8; 32];
  let h1 = [0x02_u8; 32];
  assert_ne!(chunk_aad(&h0, 0, false, 10), chunk_aad(&h1, 0, false, 10));
  assert_ne!(chunk_aad(&h0, 0, false, 10), chunk_aad(&h0, 1, false, 10));
  assert_ne!(chunk_aad(&h0, 0, false, 10), chunk_aad(&h0, 0, true, 10));
  assert_ne!(chunk_aad(&h0, 0, true, 10), chunk_aad(&h0, 0, true, 11));
}

#[test]
fn merkle_fold_handles_single_even_odd_and_rejects_empty() -> Result<()> {
  let hdr = [0x11_u8; 32];
  std::assert_matches!(merkle_fold(&[]), Err(_));
  let l0 = merkle_leaf_hash(&chunk_aad(&hdr, 0, false, 1), b"a");
  let l1 = merkle_leaf_hash(&chunk_aad(&hdr, 1, false, 1), b"b");
  let l2 = merkle_leaf_hash(&chunk_aad(&hdr, 2, true, 1), b"c");
  assert_eq!(merkle_fold(&[l0])?, l0);
  assert_eq!(merkle_fold(&[l0, l1])?, merkle_node_hash(&l0, &l1));
  assert_eq!(
    merkle_fold(&[l0, l1, l2])?,
    merkle_node_hash(&l0, &merkle_node_hash(&l1, &l2))
  );
  assert_ne!(merkle_fold(&[l0, l1])?, merkle_fold(&[l1, l0])?);
  Ok(())
}

#[test]
fn hex_round_trip_and_length_validation() -> Result<()> {
  let digest = sha3_256(b"botge-pqc");
  let encoded = hex_encode_32(&digest);
  assert_eq!(hex_decode_32(&encoded)?, digest);
  std::assert_matches!(hex_decode_32("zz"), Err(_));
  std::assert_matches!(hex_decode_32("abcd"), Err(_));
  Ok(())
}
