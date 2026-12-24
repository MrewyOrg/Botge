//! Tests for hybrid X25519+ML-KEM-768 key encapsulation.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use anyhow::Result;
use base64::{Engine as _, engine::general_purpose::STANDARD as BASE64};

use super::{HYBRID_KEM_SEED_LEN, HybridKemCiphertext, HybridKemPublicKey, HybridKemSecretKey};

#[test]
fn round_trip_random_and_json_persistence() -> Result<()> {
  let sk = HybridKemSecretKey::generate()?;
  assert!(format!("{sk:?}").contains("HybridKemSecretKey"));
  let pk = sk.public_key();
  let json = sk.to_secret_json();
  let loaded = HybridKemSecretKey::from_secret_json(&json)?;
  assert_eq!(loaded.as_seed(), sk.as_seed());
  assert_eq!(loaded.public_key(), pk);
  assert_eq!(sk.fingerprint(), pk.fingerprint()?);
  assert_eq!(pk.fingerprint()?.len(), 64);

  let (ct, sender) = pk.encapsulate()?;
  assert!(format!("{sender:?}").contains("SharedSecret"));
  let receiver = loaded.decapsulate(&ct)?;
  assert_eq!(sender.as_bytes(), receiver.as_bytes());
  Ok(())
}

#[test]
fn deterministic_kat_and_wrong_recipient_disagree() -> Result<()> {
  let sk_a = HybridKemSecretKey::from_seed([0x11_u8; HYBRID_KEM_SEED_LEN]);
  let sk_b = HybridKemSecretKey::from_seed([0x22_u8; HYBRID_KEM_SEED_LEN]);
  let pk_a = sk_a.public_key();

  let (ct1, ss1) = pk_a.encapsulate_deterministic(&[0x33_u8; 32], &[0x44_u8; 32])?;
  let (ct2, ss2) = pk_a.encapsulate_deterministic(&[0x33_u8; 32], &[0x44_u8; 32])?;
  assert_eq!(ct1, ct2);
  assert_eq!(ss1.as_bytes(), ss2.as_bytes());
  assert_eq!(sk_a.decapsulate(&ct1)?.as_bytes(), ss1.as_bytes());
  assert_ne!(sk_b.decapsulate(&ct1)?.as_bytes(), ss1.as_bytes());
  Ok(())
}

#[test]
fn rejects_malformed_keys_and_ciphertexts() -> Result<()> {
  let sk = HybridKemSecretKey::from_seed([0x55_u8; HYBRID_KEM_SEED_LEN]);
  let pk = sk.public_key();
  let (ct, _) = pk.encapsulate_deterministic(&[0x66_u8; 32], &[0x77_u8; 32])?;

  let bad_alg_pk = HybridKemPublicKey {
    algorithm: "rsa".to_owned(),
    ..pk.clone()
  };
  std::assert_matches!(bad_alg_pk.fingerprint(), Err(_));

  let bad_x_pk = HybridKemPublicKey {
    x25519_b64: "AAAA".to_owned(),
    ..pk.clone()
  };
  std::assert_matches!(bad_x_pk.fingerprint(), Err(_));

  let bad_ml_pk = HybridKemPublicKey {
    mlkem768_b64: "AAAA".to_owned(),
    ..pk.clone()
  };
  std::assert_matches!(bad_ml_pk.encapsulate(), Err(_));

  // Valid 1184-byte length with out-of-range coefficients fails EncapsulationKey::new.
  let invalid_ml_pk = HybridKemPublicKey {
    mlkem768_b64: BASE64.encode(vec![0xff_u8; 1184]),
    ..pk.clone()
  };
  std::assert_matches!(invalid_ml_pk.encapsulate(), Err(_));

  // Invalid Base64 across public, secret, and ciphertext fields.
  std::assert_matches!(
    HybridKemPublicKey {
      x25519_b64: "!!!".to_owned(),
      ..pk.clone()
    }
    .fingerprint(),
    Err(_)
  );
  std::assert_matches!(
    HybridKemPublicKey {
      mlkem768_b64: "!!!".to_owned(),
      ..pk
    }
    .fingerprint(),
    Err(_)
  );
  std::assert_matches!(
    HybridKemSecretKey::from_secret_json(&format!(
      r#"{{"algorithm":"{}","seed_b64":"!!!"}}"#,
      HybridKemPublicKey::ALGORITHM
    )),
    Err(_)
  );
  std::assert_matches!(
    sk.decapsulate(&HybridKemCiphertext {
      x25519_ct_b64: "!!!".to_owned(),
      ..ct.clone()
    }),
    Err(_)
  );
  std::assert_matches!(
    sk.decapsulate(&HybridKemCiphertext {
      mlkem768_ct_b64: "!!!".to_owned(),
      ..ct.clone()
    }),
    Err(_)
  );

  std::assert_matches!(HybridKemSecretKey::from_secret_json("{"), Err(_));
  std::assert_matches!(
    HybridKemSecretKey::from_secret_json(r#"{"algorithm":"bad","seed_b64":"AAAA"}"#),
    Err(_)
  );
  std::assert_matches!(
    HybridKemSecretKey::from_secret_json(&format!(
      r#"{{"algorithm":"{}","seed_b64":"AAAA"}}"#,
      HybridKemPublicKey::ALGORITHM
    )),
    Err(_)
  );

  let bad_alg_ct = HybridKemCiphertext {
    algorithm: "bad".to_owned(),
    ..ct.clone()
  };
  std::assert_matches!(sk.decapsulate(&bad_alg_ct), Err(_));

  let bad_x_ct = HybridKemCiphertext {
    x25519_ct_b64: "AAAA".to_owned(),
    ..ct.clone()
  };
  std::assert_matches!(sk.decapsulate(&bad_x_ct), Err(_));

  let bad_ml_ct = HybridKemCiphertext {
    mlkem768_ct_b64: "AAAA".to_owned(),
    ..ct
  };
  std::assert_matches!(sk.decapsulate(&bad_ml_ct), Err(_));
  Ok(())
}
