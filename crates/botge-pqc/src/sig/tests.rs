//! Tests for hybrid Ed25519+ML-DSA-65 signatures and pinned trust stores.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use anyhow::Result;
use base64::{Engine as _, engine::general_purpose::STANDARD as BASE64};

use super::{
  HYBRID_SIG_SEED_LEN, HybridSignature, HybridSigningKey, HybridVerifyingKey, KeyId,
  PinnedKeyEntry, PinnedTrustStore,
};

fn flip_first_byte(b64: &str) -> Result<String> {
  let mut bytes = BASE64.decode(b64)?;
  if let Some(first) = bytes.first_mut() {
    *first ^= 0x01;
  }
  Ok(BASE64.encode(bytes))
}

#[test]
fn key_id_and_seed_serialization_round_trip() -> Result<()> {
  let sk = HybridSigningKey::generate()?;
  assert!(format!("{sk:?}").contains("HybridSigningKey"));
  let vk = sk.verifying_key();
  let id = vk.key_id()?;
  assert_eq!(KeyId::parse(id.as_str())?, id);
  assert_eq!(sk.key_id(), id);
  assert_eq!(sk.fingerprint(), vk.fingerprint()?);
  assert_eq!(id.to_string(), id.as_str());
  std::assert_matches!(KeyId::parse(""), Err(_));
  std::assert_matches!(KeyId::parse("bad/id"), Err(_));
  std::assert_matches!(KeyId::parse(&"a".repeat(65)), Err(_));

  let from_hex = HybridSigningKey::from_seed_hex(&sk.to_seed_hex())?;
  assert_eq!(from_hex.as_seed(), sk.as_seed());
  std::assert_matches!(HybridSigningKey::from_seed_hex("zz"), Err(_));
  std::assert_matches!(HybridSigningKey::from_seed_hex("abcd"), Err(_));

  let json = sk.to_secret_json();
  let from_json = HybridSigningKey::from_secret_json(&json)?;
  assert_eq!(from_json.as_seed(), sk.as_seed());
  std::assert_matches!(
    HybridSigningKey::from_secret_json(r#"{"algorithm":"bad","seed_b64":"AAAA"}"#),
    Err(_)
  );
  std::assert_matches!(
    HybridSigningKey::from_secret_json(&format!(
      r#"{{"algorithm":"{}","seed_b64":"AAAA"}}"#,
      HybridVerifyingKey::ALGORITHM
    )),
    Err(_)
  );
  Ok(())
}

#[test]
fn hybrid_sign_requires_both_components_and_context() -> Result<()> {
  let sk = HybridSigningKey::from_seed([0x42_u8; HYBRID_SIG_SEED_LEN]);
  let vk = sk.verifying_key();
  let sig = sk.sign(b"ctx-a", b"payload");
  assert_eq!(sig, sk.sign(b"ctx-a", b"payload"));
  vk.verify(b"ctx-a", b"payload", &sig)?;
  std::assert_matches!(vk.verify(b"ctx-b", b"payload", &sig), Err(_));
  std::assert_matches!(vk.verify(b"ctx-a", b"tampered", &sig), Err(_));

  let bad_ed = HybridSignature {
    ed25519_sig_b64: flip_first_byte(&sig.ed25519_sig_b64)?,
    ..sig.clone()
  };
  std::assert_matches!(vk.verify(b"ctx-a", b"payload", &bad_ed), Err(_));

  let bad_ml = HybridSignature {
    mldsa65_sig_b64: flip_first_byte(&sig.mldsa65_sig_b64)?,
    ..sig.clone()
  };
  std::assert_matches!(vk.verify(b"ctx-a", b"payload", &bad_ml), Err(_));

  let bad_alg = HybridSignature {
    algorithm: "ed25519-only".to_owned(),
    ..sig.clone()
  };
  std::assert_matches!(vk.verify(b"ctx-a", b"payload", &bad_alg), Err(_));

  let short_ed = HybridSignature {
    ed25519_sig_b64: "AAAA".to_owned(),
    ..sig.clone()
  };
  std::assert_matches!(vk.verify(b"ctx-a", b"payload", &short_ed), Err(_));

  let short_ml = HybridSignature {
    mldsa65_sig_b64: "AAAA".to_owned(),
    ..sig.clone()
  };
  std::assert_matches!(vk.verify(b"ctx-a", b"payload", &short_ml), Err(_));

  let bad_ml_decode = HybridSignature {
    mldsa65_sig_b64: BASE64.encode(vec![0xff_u8; 3309]),
    ..sig.clone()
  };
  std::assert_matches!(vk.verify(b"ctx-a", b"payload", &bad_ml_decode), Err(_));

  let bad_b64_ed_sig = HybridSignature {
    ed25519_sig_b64: "!!!".to_owned(),
    ..sig.clone()
  };
  std::assert_matches!(vk.verify(b"ctx-a", b"payload", &bad_b64_ed_sig), Err(_));

  let bad_b64_ml_sig = HybridSignature {
    mldsa65_sig_b64: "!!!".to_owned(),
    ..sig.clone()
  };
  std::assert_matches!(vk.verify(b"ctx-a", b"payload", &bad_b64_ml_sig), Err(_));

  let bad_b64_ed_vk = HybridVerifyingKey {
    ed25519_b64: "!!!".to_owned(),
    ..vk.clone()
  };
  std::assert_matches!(bad_b64_ed_vk.fingerprint(), Err(_));

  let bad_b64_ml_vk = HybridVerifyingKey {
    mldsa65_b64: "!!!".to_owned(),
    ..vk.clone()
  };
  std::assert_matches!(bad_b64_ml_vk.fingerprint(), Err(_));

  std::assert_matches!(
    HybridSigningKey::from_secret_json(&format!(
      r#"{{"algorithm":"{}","seed_b64":"!!!"}}"#,
      HybridVerifyingKey::ALGORITHM
    )),
    Err(_)
  );

  let short_ml_vk = HybridVerifyingKey {
    mldsa65_b64: "AAAA".to_owned(),
    ..vk
  };
  std::assert_matches!(short_ml_vk.verify(b"ctx-a", b"payload", &sig), Err(_));
  Ok(())
}

#[test]
fn trust_store_supports_rotation_and_rejects_revoked_or_unknown() -> Result<()> {
  let sk_old = HybridSigningKey::from_seed([0x01_u8; HYBRID_SIG_SEED_LEN]);
  let sk_new = HybridSigningKey::from_seed([0x02_u8; HYBRID_SIG_SEED_LEN]);
  let sk_unknown = HybridSigningKey::from_seed([0x03_u8; HYBRID_SIG_SEED_LEN]);

  let empty = PinnedTrustStore::default();
  assert!(empty.is_empty());

  let mut old_entry = PinnedKeyEntry::active(sk_old.verifying_key())?;
  let new_entry = PinnedKeyEntry::active(sk_new.verifying_key())?;
  let sig_old = sk_old.sign(b"ctx", b"msg");
  let sig_new = sk_new.sign(b"ctx", b"msg");
  let sig_unknown = sk_unknown.sign(b"ctx", b"msg");

  let active_store = PinnedTrustStore {
    keys: vec![old_entry.clone(), new_entry.clone()],
  };
  assert!(!active_store.is_empty());
  assert_eq!(
    active_store.verify_pinned(b"ctx", b"msg", &sig_old)?,
    old_entry.key_id
  );
  assert_eq!(
    active_store.verify_pinned(b"ctx", b"msg", &sig_new)?,
    new_entry.key_id
  );
  std::assert_matches!(
    active_store.verify_pinned(b"ctx", b"msg", &sig_unknown),
    Err(_)
  );

  old_entry.revoked = true;
  let rotated_store = PinnedTrustStore {
    keys: vec![old_entry, new_entry],
  };
  std::assert_matches!(
    rotated_store.verify_pinned(b"ctx", b"msg", &sig_old),
    Err(_)
  );
  rotated_store.verify_pinned(b"ctx", b"msg", &sig_new)?;

  let mismatched_store = PinnedTrustStore {
    keys: vec![PinnedKeyEntry {
      key_id: sk_new.verifying_key().key_id()?,
      verifying_key: sk_old.verifying_key(),
      revoked: false,
    }],
  };
  std::assert_matches!(
    mismatched_store.verify_pinned(b"ctx", b"msg", &sig_new),
    Err(_)
  );
  Ok(())
}

#[test]
fn rejects_malformed_verifying_key_fields() {
  let bad_alg = HybridVerifyingKey {
    algorithm: "bad".to_owned(),
    ed25519_b64: String::new(),
    mldsa65_b64: String::new(),
  };
  std::assert_matches!(bad_alg.fingerprint(), Err(_));

  let bad_ed = HybridVerifyingKey {
    algorithm: HybridVerifyingKey::ALGORITHM.to_owned(),
    ed25519_b64: "AAAA".to_owned(),
    mldsa65_b64: "AAAA".to_owned(),
  };
  std::assert_matches!(bad_ed.fingerprint(), Err(_));
}
