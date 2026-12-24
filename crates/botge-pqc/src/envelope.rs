//! Chunked hybrid-encrypted, Merkle-authenticated, and hybrid-signed backup envelopes.
//!
//! Each envelope seals plaintext into at least one `ChaCha20Poly1305` chunk (`64 KiB` max) with
//! unique derived nonces and index/finality/length AAD, binds all chunk ciphertexts under a
//! SHA3-256 Merkle root, wraps the data encryption key with X25519+ML-KEM-768, and signs the
//! canonical manifest header with Ed25519+ML-DSA-65.

use std::{fs::File, path::Path};

use anyhow::{Context as _, Result, ensure};
use chacha20poly1305::{AeadInOut as _, ChaCha20Poly1305, Key, KeyInit as _, Nonce};
use serde::{Deserialize, Serialize};
use zeroize::Zeroize as _;

use crate::{
  frame::{
    CHUNK_SIZE_BYTES, ENVELOPE_VERSION, KEM_DOMAIN, chunk_aad, encode_frame, hex_decode_32,
    hex_encode_32, merkle_fold, merkle_leaf_hash, sha3_256,
  },
  kem::{HybridKemCiphertext, HybridKemPublicKey, HybridKemSecretKey},
  sig::{HybridSignature, HybridSigningKey, PinnedTrustStore},
};

/// Domain context string bound to backup manifest signatures.
pub const ENVELOPE_MANIFEST_CONTEXT: &[u8] = b"botge-pqc-envelope-manifest-v1";

/// AEAD authentication tag length for `ChaCha20Poly1305`.
const AEAD_TAG_LEN: usize = 16;

/// Canonical unsigned header covered by the envelope manifest signature.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnvelopeHeader {
  /// Envelope format version (must equal [`ENVELOPE_VERSION`]).
  pub version: u8,
  /// Hybrid KEM ciphertext wrapping the per-backup content key.
  pub kem_ciphertext: HybridKemCiphertext,
  /// Total plaintext length in bytes.
  pub plaintext_len: u64,
  /// Number of AEAD chunks (always at least `1`).
  pub chunk_count: u64,
  /// Chunk plaintext limit used when sealing.
  pub chunk_size: u64,
  /// Lowercase hex SHA3-256 Merkle root over all chunk AAD and ciphertexts.
  pub merkle_root_hex: String,
}

/// Signed envelope manifest stored alongside `botge.redb.pqc`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnvelopeManifest {
  /// Authenticated envelope header.
  pub header: EnvelopeHeader,
  /// Hybrid signature over canonical JSON bytes of `header`.
  pub signature: HybridSignature,
}

impl EnvelopeManifest {
  /// Returns the canonical length-prefixed framing of `header` for signing and verification.
  #[must_use]
  pub fn header_bytes(header: &EnvelopeHeader) -> Vec<u8> {
    encode_frame(
      ENVELOPE_MANIFEST_CONTEXT,
      &[
        &[header.version],
        header.kem_ciphertext.algorithm.as_bytes(),
        header.kem_ciphertext.x25519_ct_b64.as_bytes(),
        header.kem_ciphertext.mlkem768_ct_b64.as_bytes(),
        &header.plaintext_len.to_be_bytes(),
        &header.chunk_count.to_be_bytes(),
        &header.chunk_size.to_be_bytes(),
        header.merkle_root_hex.as_bytes(),
      ],
    )
  }
}

/// Derives a unique 12-byte `ChaCha20Poly1305` nonce for `chunk_index` from `dek`.
fn derive_chunk_nonce(dek: &[u8; 32], chunk_index: u64) -> Nonce {
  let mut material = Vec::with_capacity(b"nonce".len() + 32 + 8);
  material.extend_from_slice(b"nonce");
  material.extend_from_slice(dek);
  material.extend_from_slice(&chunk_index.to_be_bytes());
  let digest = sha3_256(&material);
  let mut raw = [0_u8; 12];
  for (dst, src) in raw.iter_mut().zip(digest) {
    *dst = src;
  }
  Nonce::from(raw)
}

/// Computes the domain-separated header digest bound into every chunk's AEAD AAD.
fn envelope_header_hash(kem_ct: &HybridKemCiphertext) -> [u8; 32] {
  sha3_256(&encode_frame(
    KEM_DOMAIN,
    &[
      &[ENVELOPE_VERSION],
      kem_ct.x25519_ct_b64.as_bytes(),
      kem_ct.mlkem768_ct_b64.as_bytes(),
    ],
  ))
}

/// Converts an AEAD failure into a uniform error without leaking internal details.
fn aead_err(_err: chacha20poly1305::Error) -> anyhow::Error {
  anyhow::anyhow!("AEAD operation failed.")
}

/// Encrypts one chunk with `ChaCha20Poly1305` and returns `(chunk_aad, ciphertext_with_tag)`.
///
/// # Errors
///
/// Returns an error if AEAD encryption fails.
fn seal_chunk(
  cipher: &ChaCha20Poly1305,
  dek: &[u8; 32],
  header_hash: &[u8; 32],
  index: u64,
  is_final: bool,
  plaintext: &[u8],
) -> Result<(Vec<u8>, Vec<u8>)> {
  let aad = chunk_aad(header_hash, index, is_final, plaintext.len() as u64);
  let nonce = derive_chunk_nonce(dek, index);
  let mut buffer = plaintext.to_vec();
  cipher
    .encrypt_in_place(&nonce, &aad, &mut buffer)
    .map_err(aead_err)?;
  Ok((aad, buffer))
}

/// Decrypts and authenticates one chunk with `ChaCha20Poly1305`.
///
/// # Errors
///
/// Returns an error if the chunk is shorter than the AEAD tag or authentication fails.
fn open_chunk(
  cipher: &ChaCha20Poly1305,
  dek: &[u8; 32],
  header_hash: &[u8; 32],
  index: u64,
  is_final: bool,
  ciphertext: &[u8],
) -> Result<(Vec<u8>, Vec<u8>)> {
  ensure!(
    ciphertext.len() >= AEAD_TAG_LEN,
    "Truncated AEAD chunk {index}."
  );
  let plain_len = (ciphertext.len() - AEAD_TAG_LEN) as u64;
  let aad = chunk_aad(header_hash, index, is_final, plain_len);
  let nonce = derive_chunk_nonce(dek, index);
  let mut buffer = ciphertext.to_vec();
  cipher
    .decrypt_in_place(&nonce, &aad, &mut buffer)
    .map_err(aead_err)?;
  Ok((aad, buffer))
}

/// Seals `plaintext` in memory into `(ciphertext_bytes, EnvelopeManifest)`.
///
/// Always emits at least one chunk so empty inputs stay authenticated against truncation.
///
/// # Errors
///
/// Returns an error if encapsulation, encryption, Merkle folding, or manifest signing fails.
pub fn seal_bytes(
  plaintext: &[u8],
  recipient: &HybridKemPublicKey,
  signer: &HybridSigningKey,
) -> Result<(Vec<u8>, EnvelopeManifest)> {
  let mut out = Vec::new();
  let manifest = seal_reader(&mut &*plaintext, &mut out, recipient, signer)?;
  Ok((out, manifest))
}

/// Seals the file at `input` into encrypted `output` and returns the signed [`EnvelopeManifest`].
///
/// # Errors
///
/// Returns an error if file I/O, encapsulation, encryption, Merkle folding, or signing fails.
pub fn seal_file(
  input: &Path,
  output: &Path,
  recipient: &HybridKemPublicKey,
  signer: &HybridSigningKey,
) -> Result<EnvelopeManifest> {
  let mut src = File::open(input).context("Failed to open plaintext input for PQC sealing.")?;
  let mut dst = File::create(output).context("Failed to create ciphertext output file.")?;
  seal_reader(&mut src, &mut dst, recipient, signer)
}

/// Streams plaintext from `reader` into length-prefixed encrypted chunks in `writer`.
///
/// # Errors
///
/// Returns an error if encapsulation, reading, encryption, writing, Merkle folding, or signing
/// fails.
fn seal_reader(
  reader: &mut impl std::io::Read,
  writer: &mut impl std::io::Write,
  recipient: &HybridKemPublicKey,
  signer: &HybridSigningKey,
) -> Result<EnvelopeManifest> {
  let (kem_ct, shared) = recipient.encapsulate()?;
  let header_hash = envelope_header_hash(&kem_ct);
  let mut dek = *shared.as_bytes();
  let cipher = ChaCha20Poly1305::new(&Key::from(dek));

  let mut current = read_chunk(reader)?;
  let mut leaves = Vec::new();
  let mut total_plain = 0_u64;
  let mut chunk_index = 0_u64;

  let result = (|| -> Result<EnvelopeManifest> {
    loop {
      let next = read_chunk(reader)?;
      let is_final = next.is_empty();
      total_plain += current.len() as u64;
      let (aad, ct) = seal_chunk(&cipher, &dek, &header_hash, chunk_index, is_final, &current)?;
      leaves.push(merkle_leaf_hash(&aad, &ct));
      let ct_len = u32::try_from(ct.len()).unwrap_or(u32::MAX);
      writer.write_all(&ct_len.to_be_bytes())?;
      writer.write_all(&ct)?;
      chunk_index += 1;
      if is_final {
        break;
      }
      current = next;
    }

    let root = merkle_fold(&leaves)?;
    let header = EnvelopeHeader {
      version: ENVELOPE_VERSION,
      kem_ciphertext: kem_ct,
      plaintext_len: total_plain,
      chunk_count: chunk_index,
      chunk_size: CHUNK_SIZE_BYTES as u64,
      merkle_root_hex: hex_encode_32(&root),
    };
    let header_bytes = EnvelopeManifest::header_bytes(&header);
    let signature = signer.sign(ENVELOPE_MANIFEST_CONTEXT, &header_bytes);
    Ok(EnvelopeManifest { header, signature })
  })();
  dek.zeroize();
  result
}

/// Reads up to [`CHUNK_SIZE_BYTES`] bytes from `reader`.
///
/// # Errors
///
/// Returns an error if reading from `reader` fails.
fn read_chunk(reader: &mut impl std::io::Read) -> Result<Vec<u8>> {
  let mut buf = vec![0_u8; CHUNK_SIZE_BYTES];
  let mut filled = 0_usize;
  while filled < CHUNK_SIZE_BYTES {
    let slice = buf.get_mut(filled..).unwrap_or(&mut []);
    let read = reader.read(slice)?;
    if read == 0 {
      break;
    }
    filled += read;
  }
  buf.truncate(filled);
  Ok(buf)
}

/// Verifies `manifest` and decrypts in-memory `ciphertext` into plaintext bytes.
///
/// # Errors
///
/// Returns an error if the signer is untrusted/revoked, decryption fails, any chunk tag fails,
/// chunk counts or lengths mismatch, or the Merkle root disagrees.
pub fn open_bytes(
  ciphertext: &[u8],
  manifest: &EnvelopeManifest,
  recipient: &HybridKemSecretKey,
  trust_store: &PinnedTrustStore,
) -> Result<Vec<u8>> {
  let mut out = Vec::new();
  open_reader(
    &mut &*ciphertext,
    &mut out,
    manifest,
    recipient,
    trust_store,
  )?;
  Ok(out)
}

/// Verifies `manifest` and decrypts `input` into `output`.
///
/// # Errors
///
/// Returns an error if I/O, signature verification, decapsulation, chunk AEAD verification, or
/// Merkle root verification fails.
pub fn open_file(
  input: &Path,
  output: &Path,
  manifest: &EnvelopeManifest,
  recipient: &HybridKemSecretKey,
  trust_store: &PinnedTrustStore,
) -> Result<()> {
  let mut src = File::open(input).context("Failed to open ciphertext input.")?;
  let mut dst = File::create(output).context("Failed to create decrypted output file.")?;
  open_reader(&mut src, &mut dst, manifest, recipient, trust_store)
}

/// Verifies the signed manifest header before decrypting and Merkle-checking every chunk.
///
/// # Errors
///
/// Returns an error if version/signature/chunk checks fail, decryption fails, or I/O fails.
fn open_reader(
  reader: &mut impl std::io::Read,
  writer: &mut impl std::io::Write,
  manifest: &EnvelopeManifest,
  recipient: &HybridKemSecretKey,
  trust_store: &PinnedTrustStore,
) -> Result<()> {
  ensure!(
    manifest.header.version == ENVELOPE_VERSION,
    "Unsupported envelope version: {}",
    manifest.header.version
  );
  ensure!(
    manifest.header.chunk_count >= 1,
    "Envelope manifest must contain at least one chunk."
  );
  let header_bytes = EnvelopeManifest::header_bytes(&manifest.header);
  let _key_id = trust_store.verify_pinned(
    ENVELOPE_MANIFEST_CONTEXT,
    &header_bytes,
    &manifest.signature,
  )?;
  let expected_root = hex_decode_32(&manifest.header.merkle_root_hex)?;

  let header_hash = envelope_header_hash(&manifest.header.kem_ciphertext);
  let shared = recipient.decapsulate(&manifest.header.kem_ciphertext)?;
  let mut dek = *shared.as_bytes();
  let cipher = ChaCha20Poly1305::new(&Key::from(dek));

  let max_ct_len = manifest
    .header
    .chunk_size
    .saturating_add(AEAD_TAG_LEN as u64);
  let mut leaves = Vec::new();
  let mut total_plain = 0_u64;

  let result = (|| -> Result<()> {
    for index in 0..manifest.header.chunk_count {
      let mut len_buf = [0_u8; 4];
      reader
        .read_exact(&mut len_buf)
        .with_context(|| format!("Unexpected EOF reading chunk {index} length."))?;
      let ct_len = u32::from_be_bytes(len_buf);
      ensure!(
        u64::from(ct_len) <= max_ct_len,
        "Chunk {index} exceeds declared envelope chunk size."
      );
      let mut ct = vec![0_u8; ct_len as usize];
      reader
        .read_exact(&mut ct)
        .with_context(|| format!("Unexpected EOF reading chunk {index} payload."))?;

      let is_final = index + 1 == manifest.header.chunk_count;
      let (aad, plain) = open_chunk(&cipher, &dek, &header_hash, index, is_final, &ct)?;
      leaves.push(merkle_leaf_hash(&aad, &ct));
      total_plain += plain.len() as u64;
      writer.write_all(&plain)?;
    }

    let mut trailing = [0_u8; 1];
    ensure!(
      reader.read(&mut trailing)? == 0,
      "Ciphertext contains unexpected trailing bytes."
    );
    ensure!(
      total_plain == manifest.header.plaintext_len,
      "Decrypted plaintext length mismatch: expected {}, got {total_plain}.",
      manifest.header.plaintext_len
    );
    let actual_root = merkle_fold(&leaves)?;
    ensure!(
      actual_root == expected_root,
      "Envelope Merkle root mismatch."
    );
    Ok(())
  })();
  dek.zeroize();
  result
}

#[cfg(test)]
#[path = "envelope/tests.rs"]
mod tests;
