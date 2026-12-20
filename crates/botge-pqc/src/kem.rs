//! Hybrid post-quantum key encapsulation combining X25519 and FIPS 203 ML-KEM-768.
//!
//! Secret seeds are zeroized on drop and combined with a domain-separated SHA3-256 transcript
//! including both shared secrets, the classical ciphertext, and the classical public key.

use std::fmt;

use anyhow::{Context as _, Result, ensure};
use base64::{Engine as _, engine::general_purpose::STANDARD as BASE64};
use ml_kem::{
  B32, Decapsulate as _, KeyExport as _, Seed,
  ml_kem_768::{Ciphertext, DecapsulationKey, EncapsulationKey},
};
use serde::{Deserialize, Serialize};
use x25519_dalek::{PublicKey as X25519PublicKey, StaticSecret as X25519StaticSecret};
use zeroize::{Zeroize, ZeroizeOnDrop};

use crate::frame::{KEM_DOMAIN, encode_frame, sha3_256};

/// Byte length of the serialized X25519 component seed.
const X25519_SEED_LEN: usize = 32;

/// Byte length of the serialized ML-KEM-768 component seed.
const ML_KEM_SEED_LEN: usize = 64;

/// Total byte length of a hybrid KEM secret seed.
pub const HYBRID_KEM_SEED_LEN: usize = X25519_SEED_LEN + ML_KEM_SEED_LEN;

/// Combined 32-byte hybrid shared secret zeroized on drop.
#[derive(Clone, PartialEq, Eq, Zeroize, ZeroizeOnDrop)]
pub struct SharedSecret([u8; 32]);

impl SharedSecret {
  /// Returns the raw 32-byte shared secret.
  #[must_use]
  pub const fn as_bytes(&self) -> &[u8; 32] {
    &self.0
  }
}

impl fmt::Debug for SharedSecret {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("SharedSecret").finish_non_exhaustive()
  }
}

/// Serialized hybrid KEM public key pairing X25519 and ML-KEM-768 encapsulation keys.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HybridKemPublicKey {
  /// Algorithm identifier (`x25519-mlkem768-sha3-256`).
  pub algorithm: String,
  /// Base64-encoded 32-byte X25519 public key.
  pub x25519_b64: String,
  /// Base64-encoded 1184-byte ML-KEM-768 encapsulation key.
  pub mlkem768_b64: String,
}

impl HybridKemPublicKey {
  /// Algorithm identifier string written into key files and manifests.
  pub const ALGORITHM: &str = "x25519-mlkem768-sha3-256";

  /// Returns a SHA3-256 fingerprint of both component public keys in lowercase hex.
  ///
  /// # Errors
  ///
  /// Returns an error if either Base64 field is invalid or has the wrong length.
  pub fn fingerprint(&self) -> Result<String> {
    let (x_pk, ml_pk_bytes) = self.decode_components()?;
    let frame = encode_frame(KEM_DOMAIN, &[b"pubkey", x_pk.as_bytes(), &ml_pk_bytes]);
    Ok(hex::encode(sha3_256(&frame)))
  }

  /// Decodes both public key components and validates exact byte lengths.
  ///
  /// # Errors
  ///
  /// Returns an error if the algorithm mismatches, Base64 decoding fails, or X25519 key length is
  /// invalid.
  fn decode_components(&self) -> Result<(X25519PublicKey, Vec<u8>)> {
    ensure!(
      self.algorithm == Self::ALGORITHM,
      "Unsupported hybrid KEM algorithm: {}",
      self.algorithm
    );
    let x_bytes = BASE64
      .decode(&self.x25519_b64)
      .context("Invalid Base64 X25519 public key.")?;
    let x_arr: [u8; 32] = x_bytes
      .as_slice()
      .try_into()
      .map_err(|_err| anyhow::anyhow!("X25519 public key must be 32 bytes."))?;
    let ml_bytes = BASE64
      .decode(&self.mlkem768_b64)
      .context("Invalid Base64 ML-KEM-768 public key.")?;
    Ok((X25519PublicKey::from(x_arr), ml_bytes))
  }

  /// Decodes the ML-KEM-768 encapsulation key.
  ///
  /// # Errors
  ///
  /// Returns an error if decoding either public key component fails.
  fn mlkem_key(&self) -> Result<(X25519PublicKey, EncapsulationKey)> {
    let (x_pk, ml_bytes) = self.decode_components()?;
    let ml_arr = ml_kem::Key::<EncapsulationKey>::try_from(ml_bytes.as_slice())
      .map_err(|_err| anyhow::anyhow!("ML-KEM-768 public key has invalid length."))?;
    let ml_ek = EncapsulationKey::new(&ml_arr)
      .map_err(|_err| anyhow::anyhow!("Invalid ML-KEM-768 encapsulation key."))?;
    Ok((x_pk, ml_ek))
  }

  /// Encapsulates a fresh hybrid shared secret using OS randomness.
  ///
  /// # Errors
  ///
  /// Returns an error if the public key is invalid or OS randomness fails.
  pub fn encapsulate(&self) -> Result<(HybridKemCiphertext, SharedSecret)> {
    let mut x_eph = [0_u8; 32];
    let mut ml_m = [0_u8; 32];
    getrandom::fill(&mut x_eph).context("Failed to sample X25519 ephemeral secret.")?;
    let res = getrandom::fill(&mut ml_m).context("Failed to sample ML-KEM randomness.");
    let out = res.and_then(|()| self.encapsulate_deterministic(&x_eph, &ml_m));
    x_eph.zeroize();
    ml_m.zeroize();
    out
  }

  /// Deterministically encapsulates a hybrid shared secret for KAT testing.
  ///
  /// # Errors
  ///
  /// Returns an error if this public key cannot be decoded.
  pub fn encapsulate_deterministic(
    &self,
    x25519_ephemeral_seed: &[u8; 32],
    mlkem_randomness: &[u8; 32],
  ) -> Result<(HybridKemCiphertext, SharedSecret)> {
    let (x_pk, ml_ek) = self.mlkem_key()?;
    let eph = X25519StaticSecret::from(*x25519_ephemeral_seed);
    let ct_cl = X25519PublicKey::from(&eph);
    let ss_cl = eph.diffie_hellman(&x_pk);
    let m = B32::from(*mlkem_randomness);
    let (ct_pq, ss_pq) = ml_ek.encapsulate_deterministic(&m);
    let combined = combine_shared_secrets(
      ss_pq.as_slice(),
      ss_cl.as_bytes(),
      ct_cl.as_bytes(),
      x_pk.as_bytes(),
    );
    let ct = HybridKemCiphertext {
      algorithm: Self::ALGORITHM.to_owned(),
      x25519_ct_b64: BASE64.encode(ct_cl.as_bytes()),
      mlkem768_ct_b64: BASE64.encode(ct_pq.as_slice()),
    };
    Ok((ct, combined))
  }
}

/// Serialized hybrid KEM ciphertext pairing an X25519 ephemeral key and ML-KEM-768 ciphertext.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HybridKemCiphertext {
  /// Algorithm identifier (`x25519-mlkem768-sha3-256`).
  pub algorithm: String,
  /// Base64-encoded 32-byte X25519 ephemeral public key.
  pub x25519_ct_b64: String,
  /// Base64-encoded 1088-byte ML-KEM-768 ciphertext.
  pub mlkem768_ct_b64: String,
}

/// On-disk JSON representation of a hybrid KEM secret seed.
#[derive(Serialize, Deserialize, Zeroize, ZeroizeOnDrop)]
struct StoredKemSecret {
  /// Algorithm identifier (`x25519-mlkem768-sha3-256`).
  algorithm: String,
  /// Base64-encoded 96-byte seed (`x25519_seed[32] || mlkem768_seed[64]`).
  seed_b64: String,
}

/// Hybrid KEM secret key storing only the compact 96-byte seed, zeroized on drop.
#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub struct HybridKemSecretKey {
  /// Concatenated 32-byte X25519 seed and 64-byte ML-KEM-768 seed.
  seed: [u8; HYBRID_KEM_SEED_LEN],
}

impl fmt::Debug for HybridKemSecretKey {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("HybridKemSecretKey").finish_non_exhaustive()
  }
}

impl HybridKemSecretKey {
  /// Generates a fresh hybrid KEM secret key from OS randomness.
  ///
  /// # Errors
  ///
  /// Returns an error if OS randomness fails.
  pub fn generate() -> Result<Self> {
    let mut seed = [0_u8; HYBRID_KEM_SEED_LEN];
    getrandom::fill(&mut seed).context("Failed to generate hybrid KEM seed.")?;
    Ok(Self { seed })
  }

  /// Constructs a hybrid KEM secret key from an explicit 96-byte seed.
  #[must_use]
  pub const fn from_seed(seed: [u8; HYBRID_KEM_SEED_LEN]) -> Self {
    Self { seed }
  }

  /// Returns the compact 96-byte seed backing this key.
  #[must_use]
  pub const fn as_seed(&self) -> &[u8; HYBRID_KEM_SEED_LEN] {
    &self.seed
  }

  /// Serializes this secret key as JSON containing its Base64-encoded seed.
  #[must_use]
  pub fn to_secret_json(&self) -> String {
    format!(
      "{{\n  \"algorithm\": \"{}\",\n  \"seed_b64\": \"{}\"\n}}\n",
      HybridKemPublicKey::ALGORITHM,
      BASE64.encode(self.seed)
    )
  }

  /// Parses a hybrid KEM secret key from its JSON representation.
  ///
  /// # Errors
  ///
  /// Returns an error if JSON parsing fails, the algorithm mismatches, or the seed length is
  /// invalid.
  pub fn from_secret_json(json: &str) -> Result<Self> {
    let stored: StoredKemSecret =
      serde_json::from_str(json).context("Invalid hybrid KEM secret JSON.")?;
    ensure!(
      stored.algorithm == HybridKemPublicKey::ALGORITHM,
      "Unsupported hybrid KEM secret algorithm: {}",
      stored.algorithm
    );
    let mut bytes = BASE64
      .decode(&stored.seed_b64)
      .context("Invalid Base64 hybrid KEM seed.")?;
    let seed: Result<[u8; HYBRID_KEM_SEED_LEN]> = bytes
      .as_slice()
      .try_into()
      .map_err(|_err| anyhow::anyhow!("Hybrid KEM seed must be {HYBRID_KEM_SEED_LEN} bytes."));
    bytes.zeroize();
    Ok(Self { seed: seed? })
  }

  /// Splits the seed into X25519 and ML-KEM-768 secret keys.
  fn expand(&self) -> (X25519StaticSecret, DecapsulationKey) {
    let mut x_seed = [0_u8; X25519_SEED_LEN];
    let mut ml_seed_bytes = [0_u8; ML_KEM_SEED_LEN];
    for (dst, src) in x_seed.iter_mut().zip(self.seed.iter()) {
      *dst = *src;
    }
    for (dst, src) in ml_seed_bytes
      .iter_mut()
      .zip(self.seed.iter().skip(X25519_SEED_LEN))
    {
      *dst = *src;
    }
    let x_sk = X25519StaticSecret::from(x_seed);
    let ml_dk = DecapsulationKey::from_seed(Seed::from(ml_seed_bytes));
    x_seed.zeroize();
    ml_seed_bytes.zeroize();
    (x_sk, ml_dk)
  }

  /// Returns a SHA3-256 fingerprint of both component public keys derived from this secret key.
  #[must_use]
  pub fn fingerprint(&self) -> String {
    let (x_secret, ml_dk) = self.expand();
    let x_pub = X25519PublicKey::from(&x_secret);
    let ml_ek_bytes = ml_dk.encapsulation_key().to_bytes();
    let frame = encode_frame(
      KEM_DOMAIN,
      &[b"pubkey", x_pub.as_bytes(), ml_ek_bytes.as_slice()],
    );
    hex::encode(sha3_256(&frame))
  }

  /// Derives the corresponding public encapsulation key.
  #[must_use]
  pub fn public_key(&self) -> HybridKemPublicKey {
    let (x_secret, ml_dk) = self.expand();
    let x_pub = X25519PublicKey::from(&x_secret);
    let ml_ek_bytes = ml_dk.encapsulation_key().to_bytes();
    HybridKemPublicKey {
      algorithm: HybridKemPublicKey::ALGORITHM.to_owned(),
      x25519_b64: BASE64.encode(x_pub.as_bytes()),
      mlkem768_b64: BASE64.encode(ml_ek_bytes.as_slice()),
    }
  }

  /// Decapsulates a hybrid ciphertext to recover the combined shared secret.
  ///
  /// # Errors
  ///
  /// Returns an error if the ciphertext algorithm mismatches or either component is malformed.
  pub fn decapsulate(&self, ct: &HybridKemCiphertext) -> Result<SharedSecret> {
    ensure!(
      ct.algorithm == HybridKemPublicKey::ALGORITHM,
      "Unsupported hybrid KEM ciphertext algorithm: {}",
      ct.algorithm
    );
    let x_ct_bytes = BASE64
      .decode(&ct.x25519_ct_b64)
      .context("Invalid Base64 X25519 ciphertext.")?;
    let x_ct_arr: [u8; 32] = x_ct_bytes
      .as_slice()
      .try_into()
      .map_err(|_err| anyhow::anyhow!("X25519 ciphertext must be 32 bytes."))?;
    let ml_ct_bytes = BASE64
      .decode(&ct.mlkem768_ct_b64)
      .context("Invalid Base64 ML-KEM-768 ciphertext.")?;
    let ml_ct = Ciphertext::try_from(ml_ct_bytes.as_slice())
      .map_err(|_err| anyhow::anyhow!("ML-KEM-768 ciphertext has invalid length."))?;

    let (x_sk, ml_dk) = self.expand();
    let pk_cl = X25519PublicKey::from(&x_sk);
    let ct_cl = X25519PublicKey::from(x_ct_arr);
    let ss_cl = x_sk.diffie_hellman(&ct_cl);
    let ss_pq = ml_dk.decapsulate(&ml_ct);
    Ok(combine_shared_secrets(
      ss_pq.as_slice(),
      ss_cl.as_bytes(),
      ct_cl.as_bytes(),
      pk_cl.as_bytes(),
    ))
  }
}

/// Combines post-quantum and classical shared secrets via the certified SHA3-256 frame.
fn combine_shared_secrets(ss_pq: &[u8], ss_cl: &[u8], ct_cl: &[u8], pk_cl: &[u8]) -> SharedSecret {
  let transcript = encode_frame(KEM_DOMAIN, &[ss_pq, ss_cl, ct_cl, pk_cl]);
  SharedSecret(sha3_256(&transcript))
}

#[cfg(test)]
#[path = "kem/tests.rs"]
mod tests;
