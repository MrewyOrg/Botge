#![expect(
  clippy::assertions_on_result_states,
  clippy::expect_used,
  clippy::missing_panics_doc,
  reason = "Assertion panics describe test failures"
)]

use super::*;

#[test]
fn scenario_choices_and_labels_round_trip() {
  for scenario in [
    Scenario::Classic,
    Scenario::Pythagorean,
    Scenario::UnstableLagrange,
  ] {
    assert_eq!(Scenario::from_choice(scenario.as_str()), Some(scenario));
    assert_ne!(scenario.label(), "");
    let json = serde_json::to_string(&scenario).expect("serialize scenario");
    assert_eq!(
      serde_json::from_str::<Scenario>(&json).expect("deserialize scenario"),
      scenario
    );
  }
  assert_eq!(Scenario::from_choice("unknown"), None);
  assert_eq!(Scenario::default(), Scenario::Classic);
}

#[test]
fn size_mode_diagram_and_secret_behave_safely() {
  assert_eq!(Size::default().get(), 2);
  for value in 1..=4 {
    assert_eq!(
      Size::try_from(value).expect("valid size").get(),
      u16::try_from(value).expect("fits")
    );
  }
  assert!(Size::try_from(0).is_err());
  assert!(Size::try_from(5).is_err());
  assert_eq!(
    Size::try_from(0).expect_err("out of range").to_string(),
    "Choose size from 1 to 4."
  );
  assert!(RenderMode::default().animate());
  assert!(!RenderMode::Strip.animate());
  assert!(!Diagram::default().is_included());
  assert!(Diagram::Include.is_included());

  assert!(Secret::new("   ").is_none());
  let secret = Secret::new("  abc-123  ").expect("secret");
  assert_eq!(secret.expose(), "abc-123");
  assert_eq!(format!("{secret:?}"), "Secret([redacted])");

  assert_eq!(default_request_size(), 2);
  for (error, label) in [
    (OrbitalError::Busy, "busy"),
    (OrbitalError::Unavailable, "unavailable"),
    (OrbitalError::Refused, "refused"),
    (OrbitalError::Invalid, "invalid"),
  ] {
    assert_eq!(error.label(), label);
    assert_ne!(error.to_string(), "");
  }
}

#[test]
fn decode_helpers_enforce_bounds_and_signatures() {
  let png = b"\x89PNG\r\n\x1a\nrest";
  let webp = b"RIFF0000WEBPdata";
  assert_eq!(decode_media(&STANDARD.encode(png)).expect("png"), png);
  assert_eq!(decode_media(&STANDARD.encode(webp)).expect("webp"), webp);
  assert_eq!(decode_diagram(&STANDARD.encode(png)).expect("diag"), png);

  assert_eq!(
    decode_media(&STANDARD.encode(b"GIF89a1234")),
    Err(OrbitalError::Invalid)
  );
  assert_eq!(
    decode_media(&STANDARD.encode(b"RIFF0000NOPEdata")),
    Err(OrbitalError::Invalid)
  );
  assert_eq!(
    decode_diagram(&STANDARD.encode(webp)),
    Err(OrbitalError::Invalid)
  );
  assert_eq!(decode_limited("!!!", 16), Err(OrbitalError::Invalid));
  assert_eq!(decode_limited("", 16), Err(OrbitalError::Invalid));
  assert_eq!(
    decode_limited(&STANDARD.encode([0u8; 32]), 16),
    Err(OrbitalError::Invalid)
  );
  assert_eq!(
    decode_limited(&STANDARD.encode([b'P'; 17]), 16),
    Err(OrbitalError::Invalid)
  );
  assert_eq!(
    decode_limited(&"A".repeat(40), 16),
    Err(OrbitalError::Invalid)
  );
  let decoded: OrbitalRolloutRequest = serde_json::from_str(
    r#"{"items":[],"scenario":"classic","animate":true,"include_diagram":false}"#,
  )
  .expect("default size request");
  assert_eq!(decoded.size, 2);
  assert!(
    serde_json::from_str::<OrbitalRolloutRequest>(
      r#"{"items":[],"scenario":"classic","animate":true,"include_diagram":false,"extra":1}"#,
    )
    .is_err()
  );
}
