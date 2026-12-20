//! Tests for release `SHA256SUMS` hybrid co-signing and trust-store parsing.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use anyhow::Result;

use super::{
  parse_pinned_release_keys, pinned_release_trust_store, sign_release_sums, verify_release_sums,
};
use crate::sig::{HYBRID_SIG_SEED_LEN, HybridSigningKey};

#[test]
fn sign_and_verify_release_sums_and_reject_tampering() -> Result<()> {
  let default_store = pinned_release_trust_store()?;
  assert!(default_store.is_empty());

  let signer = HybridSigningKey::from_seed([0x91_u8; HYBRID_SIG_SEED_LEN]);
  let vk_json = serde_json::to_string(&signer.verifying_key())?;
  let store = parse_pinned_release_keys(&[vk_json.as_str()])?;
  std::assert_matches!(parse_pinned_release_keys(&["{"]), Err(_));

  let sums = b"abcd  botge-control-linux-amd64\n";
  let release_sig = sign_release_sums(sums, &signer);
  let key_id = verify_release_sums(sums, &release_sig, &store)?;
  assert_eq!(key_id, signer.verifying_key().key_id()?);

  std::assert_matches!(
    verify_release_sums(b"tampered", &release_sig, &store),
    Err(_)
  );
  let mut bad_ver = release_sig.clone();
  bad_ver.version = 2;
  std::assert_matches!(verify_release_sums(sums, &bad_ver, &store), Err(_));
  let mut bad_ctx = release_sig;
  bad_ctx.context = "other".to_owned();
  std::assert_matches!(verify_release_sums(sums, &bad_ctx, &store), Err(_));
  Ok(())
}
