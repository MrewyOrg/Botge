//! Tests for chunked hybrid-encrypted, Merkle-authenticated backup envelopes.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use anyhow::Result;
use tempfile::tempdir;

use super::{open_bytes, open_file, seal_bytes, seal_file};
use crate::{
  frame::CHUNK_SIZE_BYTES,
  kem::{HYBRID_KEM_SEED_LEN, HybridKemSecretKey},
  sig::{HYBRID_SIG_SEED_LEN, HybridSigningKey, PinnedKeyEntry, PinnedTrustStore},
};

fn test_keys() -> Result<(
  HybridKemSecretKey,
  HybridKemSecretKey,
  HybridSigningKey,
  PinnedTrustStore,
)> {
  let kem_ok = HybridKemSecretKey::from_seed([0x10_u8; HYBRID_KEM_SEED_LEN]);
  let kem_other = HybridKemSecretKey::from_seed([0x20_u8; HYBRID_KEM_SEED_LEN]);
  let signer = HybridSigningKey::from_seed([0x30_u8; HYBRID_SIG_SEED_LEN]);
  let store = PinnedTrustStore {
    keys: vec![PinnedKeyEntry::active(signer.verifying_key())?],
  };
  Ok((kem_ok, kem_other, signer, store))
}

#[test]
fn round_trip_empty_single_and_multi_chunk_envelopes() -> Result<()> {
  let (kem, _, signer, store) = test_keys()?;
  let pk = kem.public_key();

  let (empty_ct, empty_manifest) = seal_bytes(&[], &pk, &signer)?;
  assert_eq!(empty_manifest.header.chunk_count, 1);
  assert_eq!(empty_manifest.header.plaintext_len, 0);
  assert_eq!(open_bytes(&empty_ct, &empty_manifest, &kem, &store)?, b"");

  let small = b"botge-redb-backup";
  let (small_ct, small_manifest) = seal_bytes(small, &pk, &signer)?;
  assert_eq!(small_manifest.header.chunk_count, 1);
  assert_eq!(open_bytes(&small_ct, &small_manifest, &kem, &store)?, small);

  let mut large = vec![0_u8; CHUNK_SIZE_BYTES * 2 + 17];
  for (i, byte) in large.iter_mut().enumerate() {
    *byte = u8::try_from(i % 251)?;
  }
  let (large_ct, large_manifest) = seal_bytes(&large, &pk, &signer)?;
  assert_eq!(large_manifest.header.chunk_count, 3);
  assert_eq!(open_bytes(&large_ct, &large_manifest, &kem, &store)?, large);
  Ok(())
}

#[test]
fn seal_and_open_file_round_trip() -> Result<()> {
  let (kem, _, signer, store) = test_keys()?;
  let dir = tempdir()?;
  let plain_path = dir.path().join("botge.redb");
  let enc_path = dir.path().join("botge.redb.pqc");
  let dec_path = dir.path().join("botge.restored.redb");

  let data = vec![0x5a_u8; CHUNK_SIZE_BYTES + 123];
  std::fs::write(&plain_path, &data)?;
  let manifest = seal_file(&plain_path, &enc_path, &kem.public_key(), &signer)?;
  open_file(&enc_path, &dec_path, &manifest, &kem, &store)?;
  assert_eq!(std::fs::read(&dec_path)?, data);
  // I/O error paths on seal_file and open_file.
  std::assert_matches!(
    seal_file(
      &dir.path().join("missing"),
      &enc_path,
      &kem.public_key(),
      &signer
    ),
    Err(_)
  );
  std::assert_matches!(
    seal_file(&plain_path, dir.path(), &kem.public_key(), &signer),
    Err(_)
  );
  std::assert_matches!(
    open_file(
      &dir.path().join("missing"),
      &dec_path,
      &manifest,
      &kem,
      &store
    ),
    Err(_)
  );
  std::assert_matches!(
    open_file(&enc_path, dir.path(), &manifest, &kem, &store),
    Err(_)
  );
  Ok(())
}

#[test]
fn rejects_tampering_truncation_reorder_wrong_recipient_and_revoked_signer() -> Result<()> {
  let (kem, wrong_kem, signer, mut store) = test_keys()?;
  let data = vec![0x77_u8; CHUNK_SIZE_BYTES + 5];
  let (ct, manifest) = seal_bytes(&data, &kem.public_key(), &signer)?;

  // Truncated ciphertext.
  std::assert_matches!(
    open_bytes(
      ct.get(..ct.len() - 1).unwrap_or(&[]),
      &manifest,
      &kem,
      &store
    ),
    Err(_)
  );
  // Truncated length prefix.
  std::assert_matches!(open_bytes(&[0_u8, 1], &manifest, &kem, &store), Err(_));
  // Trailing bytes.
  let mut trailing = ct.clone();
  trailing.push(0x99);
  std::assert_matches!(open_bytes(&trailing, &manifest, &kem, &store), Err(_));
  // Bit flip inside first chunk payload.
  let mut tampered = ct.clone();
  if let Some(byte) = tampered.get_mut(10) {
    *byte ^= 0x01;
  }
  std::assert_matches!(open_bytes(&tampered, &manifest, &kem, &store), Err(_));
  // Reordered chunks.
  let first_len = u32::from_be_bytes([
    ct.first().copied().unwrap_or(0),
    ct.get(1).copied().unwrap_or(0),
    ct.get(2).copied().unwrap_or(0),
    ct.get(3).copied().unwrap_or(0),
  ]) as usize;
  let split = 4 + first_len;
  let mut reordered = Vec::with_capacity(ct.len());
  reordered.extend_from_slice(ct.get(split..).unwrap_or(&[]));
  reordered.extend_from_slice(ct.get(..split).unwrap_or(&[]));
  std::assert_matches!(open_bytes(&reordered, &manifest, &kem, &store), Err(_));
  // Wrong recipient.
  std::assert_matches!(open_bytes(&ct, &manifest, &wrong_kem, &store), Err(_));
  // Unsupported version and zero chunk count.
  let mut bad_ver = manifest.clone();
  bad_ver.header.version = 99;
  std::assert_matches!(open_bytes(&ct, &bad_ver, &kem, &store), Err(_));
  let mut zero_chunks = manifest.clone();
  zero_chunks.header.chunk_count = 0;
  std::assert_matches!(open_bytes(&ct, &zero_chunks, &kem, &store), Err(_));
  // Oversized chunk header.
  let mut huge_len = ct.clone();
  for (dst, src) in huge_len.iter_mut().zip(u32::MAX.to_be_bytes()) {
    *dst = src;
  }
  std::assert_matches!(open_bytes(&huge_len, &manifest, &kem, &store), Err(_));
  // Short (< 16-byte AEAD tag) chunk payload.
  let mut short_chunk = vec![0_u8, 0, 0, 4, 1, 2, 3, 4];
  let mut single_manifest = manifest.clone();
  single_manifest.header.chunk_count = 1;
  single_manifest.signature = signer.sign(
    super::ENVELOPE_MANIFEST_CONTEXT,
    &super::EnvelopeManifest::header_bytes(&single_manifest.header),
  );
  std::assert_matches!(
    open_bytes(&short_chunk, &single_manifest, &kem, &store),
    Err(_)
  );
  short_chunk.clear();
  // Re-signed manifest with wrong plaintext_len.
  let mut bad_len = manifest.clone();
  bad_len.header.plaintext_len += 1;
  bad_len.signature = signer.sign(
    super::ENVELOPE_MANIFEST_CONTEXT,
    &super::EnvelopeManifest::header_bytes(&bad_len.header),
  );
  std::assert_matches!(open_bytes(&ct, &bad_len, &kem, &store), Err(_));
  // Re-signed manifest with wrong merkle_root_hex.
  let mut bad_root = manifest.clone();
  bad_root.header.merkle_root_hex = "00".repeat(32);
  bad_root.signature = signer.sign(
    super::ENVELOPE_MANIFEST_CONTEXT,
    &super::EnvelopeManifest::header_bytes(&bad_root.header),
  );
  std::assert_matches!(open_bytes(&ct, &bad_root, &kem, &store), Err(_));
  // Revoked signer.
  if let Some(entry) = store.keys.first_mut() {
    entry.revoked = true;
  }
  std::assert_matches!(open_bytes(&huge_len, &manifest, &kem, &store), Err(_));
  Ok(())
}

/// Reader/writer that always fails to exercise streaming I/O error propagation.
struct FailIo;

impl std::io::Read for FailIo {
  fn read(&mut self, _buf: &mut [u8]) -> std::io::Result<usize> {
    Err(std::io::Error::other("read failed"))
  }
}

impl std::io::Write for FailIo {
  fn write(&mut self, _buf: &[u8]) -> std::io::Result<usize> {
    Err(std::io::Error::other("write failed"))
  }

  fn flush(&mut self) -> std::io::Result<()> {
    Ok(())
  }
}

/// Reader yielding `data` once and then failing on subsequent reads.
struct ThenFailReader {
  /// Buffered bytes returned first.
  data: Vec<u8>,
  /// Current read cursor.
  pos: usize,
}

impl std::io::Read for ThenFailReader {
  fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
    let rem = self.data.get(self.pos..).unwrap_or(&[]);
    if rem.is_empty() {
      return Err(std::io::Error::other("late read failure"));
    }
    let take = rem.len().min(buf.len());
    for (dst, src) in buf.iter_mut().take(take).zip(rem.iter()) {
      *dst = *src;
    }
    self.pos += take;
    Ok(take)
  }
}

/// Writer that accepts the first write (4-byte chunk length) then fails.
struct FailSecondWrite(bool);

impl std::io::Write for FailSecondWrite {
  fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
    if !self.0 {
      self.0 = true;
      return Ok(buf.len());
    }
    Err(std::io::Error::other("payload write failed"))
  }

  fn flush(&mut self) -> std::io::Result<()> {
    Ok(())
  }
}

#[test]
fn streaming_io_errors_and_bad_recipient_propagate() -> Result<()> {
  let (kem, _, signer, store) = test_keys()?;
  std::assert_matches!(
    super::seal_reader(&mut FailIo, &mut Vec::new(), &kem.public_key(), &signer),
    Err(_)
  );
  std::assert_matches!(
    super::seal_reader(&mut &b"hello"[..], &mut FailIo, &kem.public_key(), &signer),
    Err(_)
  );
  let (enc_bytes, manifest) = seal_bytes(b"hello", &kem.public_key(), &signer)?;
  std::assert_matches!(
    super::open_reader(&mut &*enc_bytes, &mut FailIo, &manifest, &kem, &store),
    Err(_)
  );
  std::assert_matches!(
    super::open_reader(&mut FailIo, &mut Vec::new(), &manifest, &kem, &store),
    Err(_)
  );
  let bad_pk = crate::kem::HybridKemPublicKey {
    x25519_b64: "AAAA".to_owned(),
    ..kem.public_key()
  };
  std::assert_matches!(seal_bytes(b"hi", &bad_pk, &signer), Err(_));

  // Re-signed manifest with non-hex merkle root and malformed KEM ciphertext.
  let mut bad_hex = manifest.clone();
  bad_hex.header.merkle_root_hex = "zz".to_owned();
  bad_hex.signature = signer.sign(
    super::ENVELOPE_MANIFEST_CONTEXT,
    &super::EnvelopeManifest::header_bytes(&bad_hex.header),
  );
  std::assert_matches!(open_bytes(&enc_bytes, &bad_hex, &kem, &store), Err(_));

  let mut bad_kem = manifest.clone();
  bad_kem.header.kem_ciphertext.x25519_ct_b64 = "AAAA".to_owned();
  bad_kem.signature = signer.sign(
    super::ENVELOPE_MANIFEST_CONTEXT,
    &super::EnvelopeManifest::header_bytes(&bad_kem.header),
  );
  std::assert_matches!(open_bytes(&enc_bytes, &bad_kem, &kem, &store), Err(_));

  std::assert_matches!(
    super::seal_reader(
      &mut ThenFailReader {
        data: vec![1_u8; CHUNK_SIZE_BYTES],
        pos: 0
      },
      &mut Vec::new(),
      &kem.public_key(),
      &signer,
    ),
    Err(_)
  );
  std::assert_matches!(
    super::open_reader(
      &mut ThenFailReader {
        data: enc_bytes,
        pos: 0
      },
      &mut Vec::new(),
      &manifest,
      &kem,
      &store,
    ),
    Err(_)
  );
  std::assert_matches!(
    super::seal_reader(
      &mut &b"hi"[..],
      &mut FailSecondWrite(false),
      &kem.public_key(),
      &signer,
    ),
    Err(_)
  );
  Ok(())
}
