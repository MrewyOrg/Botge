//! Signs deterministic payloads to isolate signature, timestamp, and expiration checks.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Fixture failures and assertion panics describe test failures"
)]

use axum::http::HeaderValue;
use ed25519_dalek::{Signer as _, SigningKey};

use super::*;

/// Signs the fixture payload while leaving the timestamp header independently controllable.
fn signed_headers(payload: &str, timestamp: u64, hex_signature: bool) -> HeaderMap {
  let key = SigningKey::from_bytes(&[42; 32]);
  let signature = key.sign(payload.as_bytes()).to_bytes();
  let signature = if hex_signature {
    hex::encode(signature)
  } else {
    URL_SAFE_NO_PAD.encode(signature)
  };
  let mut headers = HeaderMap::new();
  headers.insert(
    "x-signature-ed25519",
    HeaderValue::from_str(&signature).unwrap(),
  );
  headers.insert(
    "x-discord-proxy-payload",
    HeaderValue::from_str(&STANDARD.encode(payload)).unwrap(),
  );
  headers.insert("x-signature-timestamp", HeaderValue::from(timestamp));
  headers
}

#[test]
fn accepts_only_valid_signatures_and_current_claims() -> anyhow::Result<()> {
  let key = SigningKey::from_bytes(&[42; 32]).verifying_key();
  let verifier = ProxyAuthenticator::new(&hex::encode(key.as_bytes()))?;
  std::assert_matches!(ProxyAuthenticator::new("aa"), Err(_));
  let mut non_curve = [0u8; 32];
  non_curve[0] = 2;
  std::assert_matches!(ProxyAuthenticator::new(&hex::encode(non_curve)), Err(_));
  let claims = r#"{"created_at":100,"expires_at":160}"#;
  for hex_signature in [false, true] {
    assert!(verifier.verify(&signed_headers(claims, 100, hex_signature), 120));
  }
  // Standard unpadded and URL-safe Base64 encodings are accepted.
  let raw_sig = SigningKey::from_bytes(&[42; 32])
    .sign(claims.as_bytes())
    .to_bytes();
  let mut alt_headers = HeaderMap::new();
  alt_headers.insert(
    "x-signature-ed25519",
    HeaderValue::from_str(&STANDARD_NO_PAD.encode(raw_sig))?,
  );
  alt_headers.insert(
    "x-discord-proxy-payload",
    HeaderValue::from_str(&URL_SAFE.encode(claims))?,
  );
  alt_headers.insert("x-signature-timestamp", HeaderValue::from(100));
  assert!(verifier.verify(&alt_headers, 120));

  // Clock-skew upper bound is inclusive at +30s and rejected at +31s without overflow.
  assert!(verifier.verify(&signed_headers(claims, 100, false), 70));
  assert!(!verifier.verify(&signed_headers(claims, 100, false), 69));
  let max_claims = format!(r#"{{"created_at":{},"expires_at":{}}}"#, u64::MAX, u64::MAX);
  assert!(!verifier.verify(&signed_headers(&max_claims, u64::MAX, false), u64::MAX - 5));
  let equal_expiry = r#"{"created_at":100,"expires_at":100}"#;
  assert!(!verifier.verify(&signed_headers(equal_expiry, 100, false), 90));

  // Wrong Ed25519 signing key or non-UTF-8 header value fails verification.
  let wrong_key = SigningKey::from_bytes(&[99; 32]).verifying_key();
  let wrong_verifier = ProxyAuthenticator::new(&hex::encode(wrong_key.as_bytes()))?;
  assert!(!wrong_verifier.verify(&signed_headers(claims, 100, false), 120));
  let mut non_utf8 = signed_headers(claims, 100, false);
  non_utf8.insert("x-signature-timestamp", HeaderValue::from_bytes(b"\xff")?);
  assert!(!verifier.verify(&non_utf8, 120));

  assert!(!verifier.verify(&HeaderMap::new(), 120));
  assert!(!verifier.verify(&signed_headers(claims, 99, false), 120));
  assert!(!verifier.verify(&signed_headers(claims, 100, false), 160));
  assert!(!verifier.verify(&signed_headers("not JSON", 100, false), 120));
  let mut altered = signed_headers(claims, 100, false);
  altered.insert("x-discord-proxy-payload", HeaderValue::from_static("e30="));
  assert!(!verifier.verify(&altered, 120));
  Ok(())
}

#[test]
fn malformed_signature_encodings_do_not_bypass_signed_payload_validation() -> anyhow::Result<()> {
  let key = SigningKey::from_bytes(&[42; 32]).verifying_key();
  let verifier = ProxyAuthenticator::new(&hex::encode(key.as_bytes()))?;
  let claims = r#"{"created_at":100,"expires_at":160}"#;
  for encoded in [
    "g".repeat(128),
    "%".repeat(128),
    STANDARD.encode([0; 63]),
    STANDARD.encode([0; 65]),
  ] {
    let mut headers = signed_headers(claims, 100, true);
    headers.insert("x-signature-ed25519", HeaderValue::from_str(&encoded)?);
    assert!(!verifier.verify(&headers, 120));
  }
  let mut headers = signed_headers(claims, 100, true);
  headers.insert("x-discord-proxy-payload", HeaderValue::from_static("%"));
  assert!(!verifier.verify(&headers, 120));
  std::assert_matches!(ProxyAuthenticator::new("not hexadecimal"), Err(_));
  Ok(())
}
