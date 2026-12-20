//! Domain-separated length-prefixed framing, SHA3-256 hashing, and Merkle folding.
//!
//! All protocol constants match `pqc/proofs/spec.json` and the Lean 4 injectivity proofs in
//! `pqc/proofs/lean/BotgePqcLean/Envelope.lean`.

use anyhow::Result;
use sha3::{Digest as _, Sha3_256};

/// Plaintext chunk size in bytes (64 KiB) for streaming backup envelopes.
pub const CHUNK_SIZE_BYTES: usize = 65_536;

/// Current backup envelope manifest schema version.
pub const ENVELOPE_VERSION: u8 = 1;

/// Current audit chain schema version.
pub const AUDIT_CHAIN_VERSION: u8 = 1;

/// Domain-separation tag for hybrid KEM secret combination.
pub const KEM_DOMAIN: &[u8] = b"botge-pqc-kem-v1";

/// Domain-separation tag for hybrid signature transcripts.
pub const SIG_DOMAIN: &[u8] = b"botge-pqc-sig-v1";

/// Domain-separation tag for audit-chain entry link hashing.
pub const AUDIT_DOMAIN: &[u8] = b"botge-pqc-audit-v1";

/// Four-byte tag prefixed to chunk AEAD associated data.
pub const CHUNK_AAD_TAG: &[u8] = b"PQC1";

/// Four-byte tag prefixed to audit-chain entry link frames.
pub const AUDIT_ENTRY_TAG: &[u8] = b"AUD1";

/// Single-byte Merkle leaf domain prefix (`0x00`).
pub const MERKLE_LEAF_PREFIX: u8 = 0x00;

/// Single-byte Merkle internal node domain prefix (`0x01`).
pub const MERKLE_NODE_PREFIX: u8 = 0x01;

/// Encodes `domain` followed by length-prefixed `fields` into an unambiguous byte frame.
///
/// Mirrors `BotgePqcLean.Combiner.encodeFrame`: `u64_be(len(domain)) || domain ||
/// u64_be(len(fields)) || for f in fields { u64_be(len(f)) || f }`.
#[must_use]
pub fn encode_frame(domain: &[u8], fields: &[&[u8]]) -> Vec<u8> {
  let payload_len: usize = fields.iter().map(|field| 8 + field.len()).sum();
  let mut out = Vec::with_capacity(8 + domain.len() + 8 + payload_len);
  push_len_prefixed(&mut out, domain);
  out.extend_from_slice(&(fields.len() as u64).to_be_bytes());
  for field in fields {
    push_len_prefixed(&mut out, field);
  }
  out
}

/// Appends an 8-byte big-endian length prefix followed by `bytes` to `out`.
fn push_len_prefixed(out: &mut Vec<u8>, bytes: &[u8]) {
  out.extend_from_slice(&(bytes.len() as u64).to_be_bytes());
  out.extend_from_slice(bytes);
}

/// Computes the 32-byte SHA3-256 digest of `bytes`.
#[must_use]
pub fn sha3_256(bytes: &[u8]) -> [u8; 32] {
  let digest = Sha3_256::digest(bytes);
  let mut out = [0_u8; 32];
  out.copy_from_slice(&digest);
  out
}

/// Computes the domain-separated Merkle leaf hash `SHA3-256(0x00 || chunk_aad || chunk_ct)`.
#[must_use]
pub fn merkle_leaf_hash(chunk_aad: &[u8], chunk_ct: &[u8]) -> [u8; 32] {
  let mut hasher = Sha3_256::new();
  hasher.update([MERKLE_LEAF_PREFIX]);
  hasher.update((chunk_aad.len() as u64).to_be_bytes());
  hasher.update(chunk_aad);
  hasher.update(chunk_ct);
  let mut out = [0_u8; 32];
  out.copy_from_slice(&hasher.finalize());
  out
}

/// Computes the domain-separated Merkle internal hash `SHA3-256(0x01 || left || right)`.
#[must_use]
pub fn merkle_node_hash(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
  let mut hasher = Sha3_256::new();
  hasher.update([MERKLE_NODE_PREFIX]);
  hasher.update(left);
  hasher.update(right);
  let mut out = [0_u8; 32];
  out.copy_from_slice(&hasher.finalize());
  out
}

/// Folds a non-empty list of leaf hashes into a right-associated linear Merkle chain.
///
/// Mirrors `BotgePqcLean.Envelope.merkleFold`: single leaf returns itself; otherwise folds from
/// the right via `merkle_node_hash(head, tail_root)`.
///
/// # Errors
///
/// Returns an error if `leaves` is empty.
pub fn merkle_fold(leaves: &[[u8; 32]]) -> Result<[u8; 32]> {
  let mut iter = leaves.iter().rev();
  let mut acc = *iter
    .next()
    .ok_or_else(|| anyhow::anyhow!("Merkle fold requires at least one leaf."))?;
  for leaf in iter {
    acc = merkle_node_hash(leaf, &acc);
  }
  Ok(acc)
}

/// Encodes canonical authenticated associated data for a backup envelope chunk.
///
/// Mirrors `BotgePqcLean.Envelope.chunkAad`.
#[must_use]
pub fn chunk_aad(
  header_hash: &[u8; 32],
  chunk_index: u64,
  is_final: bool,
  payload_len: u64,
) -> Vec<u8> {
  encode_frame(
    CHUNK_AAD_TAG,
    &[
      header_hash,
      &chunk_index.to_be_bytes(),
      &[u8::from(is_final)],
      &payload_len.to_be_bytes(),
    ],
  )
}

/// Encodes a fixed 32-byte digest into lowercase hex.
#[must_use]
pub fn hex_encode_32(bytes: &[u8; 32]) -> String {
  hex::encode(bytes)
}

/// Decodes a lowercase/uppercase hex string into a fixed 32-byte array.
///
/// # Errors
///
/// Returns an error if `encoded` is not valid hex or does not decode to 32 bytes.
pub fn hex_decode_32(encoded: &str) -> Result<[u8; 32]> {
  let bytes = hex::decode(encoded)?;
  bytes
    .as_slice()
    .try_into()
    .map_err(|_err| anyhow::anyhow!("Expected 32-byte hex value, got {} bytes.", bytes.len()))
}

#[cfg(test)]
#[path = "frame/tests.rs"]
mod tests;
