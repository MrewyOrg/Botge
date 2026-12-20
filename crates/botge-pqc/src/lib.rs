//! Hybrid post-quantum cryptography primitives for `botge-control`.
//!
//! Pairs classical X25519/Ed25519 with FIPS 203 ML-KEM-768 and FIPS 204 ML-DSA-65 using
//! domain-separated SHA3-256 framing certified against `pqc/proofs/spec.json`, plus chunked
//! `ChaCha20Poly1305` backup envelopes, hash-chained signed audit logs, and release co-signing.

pub mod audit;
pub mod envelope;
pub mod frame;
pub mod kem;
pub mod release;
pub mod sig;

#[doc(inline)]
pub use audit::{AuditChain, AuditEntry};
#[doc(inline)]
pub use envelope::{EnvelopeManifest, open_bytes, open_file, seal_bytes, seal_file};
#[doc(inline)]
pub use frame::{
  AUDIT_CHAIN_VERSION, AUDIT_DOMAIN, AUDIT_ENTRY_TAG, CHUNK_AAD_TAG, CHUNK_SIZE_BYTES,
  ENVELOPE_VERSION, KEM_DOMAIN, MERKLE_LEAF_PREFIX, MERKLE_NODE_PREFIX, SIG_DOMAIN, encode_frame,
  merkle_fold, merkle_leaf_hash, sha3_256,
};
#[doc(inline)]
pub use kem::{HybridKemCiphertext, HybridKemPublicKey, HybridKemSecretKey, SharedSecret};
#[doc(inline)]
pub use release::{
  PINNED_RELEASE_KEYS, RELEASE_SUMS_CONTEXT, ReleaseSignature, pinned_release_trust_store,
  sign_release_sums, verify_release_sums,
};
#[doc(inline)]
pub use sig::{
  HybridSignature, HybridSigningKey, HybridVerifyingKey, KeyId, PinnedKeyEntry, PinnedTrustStore,
};

// Keep native test allocation behavior aligned with the executable.
#[cfg(all(test, not(miri)))]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;
