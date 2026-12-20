//! Hybrid post-quantum signatures combining Ed25519 and FIPS 204 ML-DSA-65 with key pinning.
//!
//! Both component signatures must verify over the same domain-separated transcript for any
//! signature to be accepted, and pinned trust stores support rotation and revocation.

use std::{collections::BTreeSet, fmt};

use anyhow::{Context as _, Result, ensure};
use base64::{Engine as _, engine::general_purpose::STANDARD as BASE64};
use ed25519_dalek::{
  Signature as EdSignature, Signer as _, SigningKey as EdSigningKey, Verifier as _,
  VerifyingKey as EdVerifyingKey,
};
use ml_dsa::{
  EncodedSignature, EncodedVerifyingKey, KeyExport as _, Keypair as _, MlDsa65, Seed as MlDsaSeed,
  Signature as MlDsaSignature, SigningKey as MlDsaSigningKey, VerifyingKey as MlDsaVerifyingKey,
};
use serde::{Deserialize, Serialize};
use zeroize::{Zeroize, ZeroizeOnDrop};

use crate::frame::{SIG_DOMAIN, encode_frame, sha3_256};

/// Byte length of the Ed25519 component seed.
const ED25519_SEED_LEN: usize = 32;

/// Byte length of the ML-DSA-65 component seed.
const ML_DSA_SEED_LEN: usize = 32;

/// Total byte length of a hybrid signing seed.
pub const HYBRID_SIG_SEED_LEN: usize = ED25519_SEED_LEN + ML_DSA_SEED_LEN;

/// Validated short key identifier derived from a hybrid verifying key fingerprint.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub struct KeyId(String);

impl KeyId {
  /// Constructs a [`KeyId`] from the first 16 hex characters of `vk`'s fingerprint.
  ///
  /// # Errors
  ///
  /// Returns an error if `vk` cannot be decoded.
  pub fn from_verifying_key(vk: &HybridVerifyingKey) -> Result<Self> {
    let fp = vk.fingerprint()?;
    let short = fp.get(..16).unwrap_or(&fp);
    Ok(Self(short.to_owned()))
  }

  /// Parses a non-empty ASCII key identifier.
  ///
  /// # Errors
  ///
  /// Returns an error if `raw` is empty or contains disallowed characters.
  pub fn parse(raw: &str) -> Result<Self> {
    ensure!(!raw.is_empty(), "Key identifier must not be empty.");
    ensure!(
      raw.len() <= 64
        && raw
          .bytes()
          .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_')),
      "Key identifier contains invalid characters."
    );
    Ok(Self(raw.to_owned()))
  }

  /// Returns the key identifier as a string slice.
  #[must_use]
  pub fn as_str(&self) -> &str {
    &self.0
  }
}

impl fmt::Display for KeyId {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(&self.0)
  }
}

/// Serialized hybrid verifying key pairing Ed25519 and ML-DSA-65 public keys.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HybridVerifyingKey {
  /// Algorithm identifier (`ed25519-mldsa65-sha3-256`).
  pub algorithm: String,
  /// Base64-encoded 32-byte Ed25519 verifying key.
  pub ed25519_b64: String,
  /// Base64-encoded 1952-byte ML-DSA-65 verifying key.
  pub mldsa65_b64: String,
}

impl HybridVerifyingKey {
  /// Algorithm identifier string written into key files and signatures.
  pub const ALGORITHM: &str = "ed25519-mldsa65-sha3-256";

  /// Returns a SHA3-256 fingerprint of both verifying keys in lowercase hex.
  ///
  /// # Errors
  ///
  /// Returns an error if either Base64 field is invalid or malformed.
  pub fn fingerprint(&self) -> Result<String> {
    let (ed_vk, ml_vk_bytes) = self.decode_raw()?;
    let frame = encode_frame(SIG_DOMAIN, &[b"pubkey", ed_vk.as_bytes(), &ml_vk_bytes]);
    Ok(hex::encode(sha3_256(&frame)))
  }

  /// Computes the derived [`KeyId`] for this verifying key.
  ///
  /// # Errors
  ///
  /// Returns an error if decoding this verifying key fails.
  pub fn key_id(&self) -> Result<KeyId> {
    KeyId::from_verifying_key(self)
  }

  /// Decodes raw Ed25519 and ML-DSA-65 verifying key bytes.
  ///
  /// # Errors
  ///
  /// Returns an error if the algorithm mismatches, Base64 decoding fails, or the Ed25519 key is
  /// invalid.
  fn decode_raw(&self) -> Result<(EdVerifyingKey, Vec<u8>)> {
    ensure!(
      self.algorithm == Self::ALGORITHM,
      "Unsupported hybrid signature algorithm: {}",
      self.algorithm
    );
    let ed_bytes = BASE64
      .decode(&self.ed25519_b64)
      .context("Invalid Base64 Ed25519 verifying key.")?;
    let ed_arr: [u8; 32] = ed_bytes
      .as_slice()
      .try_into()
      .map_err(|_err| anyhow::anyhow!("Ed25519 verifying key must be 32 bytes."))?;
    let ed_vk = EdVerifyingKey::from_bytes(&ed_arr).context("Invalid Ed25519 verifying key.")?;
    let ml_bytes = BASE64
      .decode(&self.mldsa65_b64)
      .context("Invalid Base64 ML-DSA-65 verifying key.")?;
    Ok((ed_vk, ml_bytes))
  }

  /// Verifies that both Ed25519 and ML-DSA-65 signatures hold over `(context, message)`.
  ///
  /// # Errors
  ///
  /// Returns an error if decoding fails or either component signature is invalid.
  pub fn verify(&self, context: &[u8], message: &[u8], sig: &HybridSignature) -> Result<()> {
    ensure!(
      sig.algorithm == Self::ALGORITHM,
      "Unsupported hybrid signature algorithm: {}",
      sig.algorithm
    );
    let (ed_vk, ml_bytes) = self.decode_raw()?;
    let ml_vk_arr = EncodedVerifyingKey::<MlDsa65>::try_from(ml_bytes.as_slice())
      .map_err(|_err| anyhow::anyhow!("ML-DSA-65 verifying key has invalid length."))?;
    let ml_vk = MlDsaVerifyingKey::<MlDsa65>::decode(&ml_vk_arr);

    let ed_sig_bytes = BASE64
      .decode(&sig.ed25519_sig_b64)
      .context("Invalid Base64 Ed25519 signature.")?;
    let ed_sig =
      EdSignature::from_slice(&ed_sig_bytes).context("Invalid Ed25519 signature length.")?;

    let ml_sig_bytes = BASE64
      .decode(&sig.mldsa65_sig_b64)
      .context("Invalid Base64 ML-DSA-65 signature.")?;
    let ml_sig_arr = EncodedSignature::<MlDsa65>::try_from(ml_sig_bytes.as_slice())
      .map_err(|_err| anyhow::anyhow!("ML-DSA-65 signature has invalid length."))?;
    let ml_sig = MlDsaSignature::<MlDsa65>::decode(&ml_sig_arr)
      .ok_or_else(|| anyhow::anyhow!("Malformed ML-DSA-65 signature encoding."))?;

    let transcript = encode_frame(SIG_DOMAIN, &[context, message]);
    ed_vk
      .verify(&transcript, &ed_sig)
      .context("Ed25519 signature verification failed.")?;
    ml_vk
      .verify(&transcript, &ml_sig)
      .map_err(|_err| anyhow::anyhow!("ML-DSA-65 signature verification failed."))?;
    Ok(())
  }
}

/// Serialized hybrid signature containing both Ed25519 and ML-DSA-65 signatures.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HybridSignature {
  /// Algorithm identifier (`ed25519-mldsa65-sha3-256`).
  pub algorithm: String,
  /// Identifier of the signing key.
  pub key_id: KeyId,
  /// Base64-encoded 64-byte Ed25519 signature.
  pub ed25519_sig_b64: String,
  /// Base64-encoded 3309-byte ML-DSA-65 signature.
  pub mldsa65_sig_b64: String,
}

/// On-disk JSON representation of a hybrid signing seed.
#[derive(Serialize, Deserialize, Zeroize, ZeroizeOnDrop)]
struct StoredSigningSecret {
  /// Algorithm identifier (`ed25519-mldsa65-sha3-256`).
  algorithm: String,
  /// Base64-encoded 64-byte seed (`ed25519_seed[32] || mldsa65_seed[32]`).
  seed_b64: String,
}

/// Hybrid signing key storing only the compact 64-byte seed, zeroized on drop.
#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub struct HybridSigningKey {
  /// Concatenated 32-byte Ed25519 seed and 32-byte ML-DSA-65 seed.
  seed: [u8; HYBRID_SIG_SEED_LEN],
}

impl fmt::Debug for HybridSigningKey {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("HybridSigningKey").finish_non_exhaustive()
  }
}

impl HybridSigningKey {
  /// Generates a fresh hybrid signing key from OS randomness.
  ///
  /// # Errors
  ///
  /// Returns an error if OS randomness fails.
  pub fn generate() -> Result<Self> {
    let mut seed = [0_u8; HYBRID_SIG_SEED_LEN];
    getrandom::fill(&mut seed).context("Failed to generate hybrid signing seed.")?;
    Ok(Self { seed })
  }

  /// Constructs a hybrid signing key from an explicit 64-byte seed.
  #[must_use]
  pub const fn from_seed(seed: [u8; HYBRID_SIG_SEED_LEN]) -> Self {
    Self { seed }
  }

  /// Returns the compact 64-byte seed backing this key.
  #[must_use]
  pub const fn as_seed(&self) -> &[u8; HYBRID_SIG_SEED_LEN] {
    &self.seed
  }

  /// Encodes this key's 64-byte seed as lowercase hexadecimal.
  #[must_use]
  pub fn to_seed_hex(&self) -> String {
    hex::encode(self.seed)
  }

  /// Parses a hybrid signing key from a 128-character hexadecimal seed string.
  ///
  /// # Errors
  ///
  /// Returns an error if `encoded` is invalid hex or not 64 bytes.
  pub fn from_seed_hex(encoded: &str) -> Result<Self> {
    let mut bytes = hex::decode(encoded.trim()).context("Invalid hex hybrid signing seed.")?;
    let seed: Result<[u8; HYBRID_SIG_SEED_LEN]> = bytes
      .as_slice()
      .try_into()
      .map_err(|_err| anyhow::anyhow!("Hybrid signing seed must be {HYBRID_SIG_SEED_LEN} bytes."));
    bytes.zeroize();
    Ok(Self { seed: seed? })
  }

  /// Serializes this secret key as JSON containing its Base64-encoded seed.
  #[must_use]
  pub fn to_secret_json(&self) -> String {
    format!(
      "{{\n  \"algorithm\": \"{}\",\n  \"seed_b64\": \"{}\"\n}}\n",
      HybridVerifyingKey::ALGORITHM,
      BASE64.encode(self.seed)
    )
  }

  /// Parses a hybrid signing key from its JSON representation.
  ///
  /// # Errors
  ///
  /// Returns an error if JSON parsing fails, the algorithm mismatches, or the seed length is
  /// invalid.
  pub fn from_secret_json(json: &str) -> Result<Self> {
    let stored: StoredSigningSecret =
      serde_json::from_str(json).context("Invalid hybrid signing secret JSON.")?;
    ensure!(
      stored.algorithm == HybridVerifyingKey::ALGORITHM,
      "Unsupported hybrid signing secret algorithm: {}",
      stored.algorithm
    );
    let mut bytes = BASE64
      .decode(&stored.seed_b64)
      .context("Invalid Base64 hybrid signing seed.")?;
    let seed: Result<[u8; HYBRID_SIG_SEED_LEN]> = bytes
      .as_slice()
      .try_into()
      .map_err(|_err| anyhow::anyhow!("Hybrid signing seed must be {HYBRID_SIG_SEED_LEN} bytes."));
    bytes.zeroize();
    Ok(Self { seed: seed? })
  }

  /// Expands the seed into Ed25519 and ML-DSA-65 signing keys.
  fn expand(&self) -> (EdSigningKey, MlDsaSigningKey<MlDsa65>) {
    let mut ed_seed = [0_u8; ED25519_SEED_LEN];
    let mut ml_seed = [0_u8; ML_DSA_SEED_LEN];
    for (dst, src) in ed_seed.iter_mut().zip(self.seed.iter()) {
      *dst = *src;
    }
    for (dst, src) in ml_seed
      .iter_mut()
      .zip(self.seed.iter().skip(ED25519_SEED_LEN))
    {
      *dst = *src;
    }
    let ed_sk = EdSigningKey::from_bytes(&ed_seed);
    let ml_sk = MlDsaSigningKey::<MlDsa65>::from_seed(&MlDsaSeed::from(ml_seed));
    ed_seed.zeroize();
    ml_seed.zeroize();
    (ed_sk, ml_sk)
  }

  /// Derives the corresponding public verifying key.
  #[must_use]
  pub fn verifying_key(&self) -> HybridVerifyingKey {
    let (ed_signer, ml_sk) = self.expand();
    let ed_public = ed_signer.verifying_key();
    let ml_vk_bytes = ml_sk.verifying_key().to_bytes();
    HybridVerifyingKey {
      algorithm: HybridVerifyingKey::ALGORITHM.to_owned(),
      ed25519_b64: BASE64.encode(ed_public.as_bytes()),
      mldsa65_b64: BASE64.encode(ml_vk_bytes.as_slice()),
    }
  }

  /// Returns a SHA3-256 fingerprint of both verifying keys derived from this signing key.
  #[must_use]
  pub fn fingerprint(&self) -> String {
    let (ed_signer, ml_sk) = self.expand();
    let ed_public = ed_signer.verifying_key();
    let ml_vk_bytes = ml_sk.verifying_key().to_bytes();
    let frame = encode_frame(
      SIG_DOMAIN,
      &[b"pubkey", ed_public.as_bytes(), ml_vk_bytes.as_slice()],
    );
    hex::encode(sha3_256(&frame))
  }

  /// Returns the derived short [`KeyId`] for this signing key.
  #[must_use]
  pub fn key_id(&self) -> KeyId {
    let fp = self.fingerprint();
    KeyId(fp.get(..16).unwrap_or(&fp).to_owned())
  }

  /// Signs `message` under `context` with both Ed25519 and deterministic ML-DSA-65.
  #[must_use]
  pub fn sign(&self, context: &[u8], message: &[u8]) -> HybridSignature {
    let (ed_sk, ml_sk) = self.expand();
    let key_id = self.key_id();
    let transcript = encode_frame(SIG_DOMAIN, &[context, message]);
    let ed_sig = ed_sk.sign(&transcript);
    let ml_sig = ml_sk.sign(&transcript);
    HybridSignature {
      algorithm: HybridVerifyingKey::ALGORITHM.to_owned(),
      key_id,
      ed25519_sig_b64: BASE64.encode(ed_sig.to_bytes()),
      mldsa65_sig_b64: BASE64.encode(ml_sig.encode().as_slice()),
    }
  }
}

/// One pinned verifying key entry supporting key rotation and explicit revocation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PinnedKeyEntry {
  /// Derived identifier for `verifying_key`.
  pub key_id: KeyId,
  /// Hybrid verifying key material.
  pub verifying_key: HybridVerifyingKey,
  /// Whether this key has been explicitly revoked.
  #[serde(default)]
  pub revoked: bool,
}

impl PinnedKeyEntry {
  /// Wraps `verifying_key` as an active (non-revoked) pinned entry.
  ///
  /// # Errors
  ///
  /// Returns an error if deriving the key ID fails.
  pub fn active(verifying_key: HybridVerifyingKey) -> Result<Self> {
    let key_id = verifying_key.key_id()?;
    Ok(Self {
      key_id,
      verifying_key,
      revoked: false,
    })
  }
}

/// Set of pinned hybrid verifying keys with revocation checks.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PinnedTrustStore {
  /// Pinned entries accepted during verification when not revoked.
  #[serde(default)]
  pub keys: Vec<PinnedKeyEntry>,
}

impl PinnedTrustStore {
  /// Returns a trust store pinning a single active verifying key.
  ///
  /// # Errors
  ///
  /// Returns an error if deriving the key ID fails.
  pub fn single(verifying_key: HybridVerifyingKey) -> Result<Self> {
    Ok(Self {
      keys: vec![PinnedKeyEntry::active(verifying_key)?],
    })
  }

  /// Returns `true` if no keys are pinned in this store.
  #[must_use]
  pub const fn is_empty(&self) -> bool {
    self.keys.is_empty()
  }

  /// Verifies that `sig` matches an active (non-revoked) pinned key over `(context, message)`.
  ///
  /// Mirrors `BotgePqcLean.Combiner.thm_hybrid_sig_and_pinning`: rejects unknown, revoked, or
  /// partially forged signatures.
  ///
  /// # Errors
  ///
  /// Returns an error if `sig.key_id` is not pinned, is revoked, has a mismatched entry ID, or
  /// fails hybrid signature verification.
  pub fn verify_pinned(
    &self,
    context: &[u8],
    message: &[u8],
    sig: &HybridSignature,
  ) -> Result<KeyId> {
    let revoked_ids: BTreeSet<&KeyId> = self
      .keys
      .iter()
      .filter(|entry| entry.revoked)
      .map(|entry| &entry.key_id)
      .collect();
    ensure!(
      !revoked_ids.contains(&sig.key_id),
      "Signing key {} is revoked.",
      sig.key_id
    );
    let entry = self
      .keys
      .iter()
      .find(|candidate| candidate.key_id == sig.key_id && !candidate.revoked)
      .with_context(|| format!("Signing key {} is not pinned in trust store.", sig.key_id))?;
    let derived = entry.verifying_key.key_id()?;
    ensure!(
      derived == entry.key_id,
      "Pinned trust store entry {} does not match key fingerprint {derived}.",
      entry.key_id
    );
    entry.verifying_key.verify(context, message, sig)?;
    Ok(entry.key_id.clone())
  }
}

#[cfg(test)]
#[path = "sig/tests.rs"]
mod tests;
