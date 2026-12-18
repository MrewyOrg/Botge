//! Exercises wire structs, secrets, and media limits.

#![expect(
  clippy::assertions_on_result_states,
  clippy::missing_panics_doc,
  clippy::unwrap_used,
  reason = "Fixture errors and assertion panics describe test failures"
)]

use base64::{Engine as _, engine::general_purpose::STANDARD};

use super::{
  ComposeRolloutRequest, Diagram, MAX_DIAGRAM_BYTES, MAX_MEDIA_BYTES, RenderMode, RoboticsError,
  Secret, Size, decode_diagram, decode_limited, decode_media,
};

#[test]
fn bounds_secret_and_render_flags() {
  assert_eq!(Size::default().get(), 2);
  assert_eq!(Size::try_from(1).unwrap().get(), 1);
  assert_eq!(Size::try_from(4).unwrap().get(), 4);
  assert_eq!(
    Size::try_from(0).unwrap_err().to_string(),
    "Choose size from 1 to 4."
  );
  assert!(Size::try_from(5).is_err());
  assert!(Size::try_from(i64::from(u16::MAX) + 1).is_err());

  assert!(RenderMode::default().animate());
  assert!(!RenderMode::Strip.animate());
  assert!(Diagram::Include.is_included());
  assert!(!Diagram::default().is_included());

  let secret = Secret::new("  token  ").unwrap();
  assert_eq!(secret.expose(), "token");
  assert_eq!(format!("{secret:?}"), "Secret([redacted])");
  assert!(Secret::new("   ").is_none());

  for error in [
    RoboticsError::Busy,
    RoboticsError::Unavailable,
    RoboticsError::Refused,
    RoboticsError::Invalid,
  ] {
    assert_ne!(error.to_string(), "");
    assert_ne!(error.label(), "");
  }
}

#[test]
fn decodes_webp_and_png_and_rejects_the_rest() {
  let webp = STANDARD.encode(b"RIFF\0\0\0\0WEBP");
  let png = STANDARD.encode(b"\x89PNG\r\n\x1a\nok");
  assert!(decode_media(&webp).unwrap().starts_with(b"RIFF"));
  assert!(decode_media(&png).unwrap().starts_with(b"\x89PNG"));
  assert_eq!(
    decode_media(&STANDARD.encode(b"hello")),
    Err(RoboticsError::Invalid)
  );
  assert_eq!(decode_media("!!!"), Err(RoboticsError::Invalid));
  assert_eq!(decode_media(""), Err(RoboticsError::Invalid));
  assert_eq!(
    decode_limited(&STANDARD.encode(vec![b'P'; 17]), 16),
    Err(RoboticsError::Invalid)
  );
  let too_long = "A".repeat(MAX_MEDIA_BYTES.div_ceil(3) * 4 + 5);
  assert_eq!(decode_media(&too_long), Err(RoboticsError::Invalid));
  #[cfg(not(miri))]
  {
    let huge = STANDARD.encode(vec![b'P'; MAX_MEDIA_BYTES + 1]);
    assert_eq!(decode_media(&huge), Err(RoboticsError::Invalid))
  };

  assert!(decode_diagram(&png).is_ok());
  assert_eq!(decode_diagram(&webp), Err(RoboticsError::Invalid));
  let long_diagram = "A".repeat(MAX_DIAGRAM_BYTES.div_ceil(3) * 4 + 5);
  assert_eq!(decode_diagram(&long_diagram), Err(RoboticsError::Invalid));
  #[cfg(not(miri))]
  {
    let huge_png = STANDARD.encode([0x89, b'P', b'N', b'G', 0, 0, 0, 0].repeat(MAX_DIAGRAM_BYTES));
    assert_eq!(decode_diagram(&huge_png), Err(RoboticsError::Invalid))
  };
}

#[test]
fn rejects_unknown_request_fields_and_defaults_size() {
  let decoded: ComposeRolloutRequest =
    serde_json::from_str(r#"{"items":[],"animate":true,"include_diagram":false}"#).unwrap();
  assert_eq!(decoded.size, 2);
  let error = serde_json::from_str::<ComposeRolloutRequest>(
    r#"{"items":[],"animate":true,"include_diagram":false,"extra":1}"#,
  );
  assert!(error.is_err());
}
