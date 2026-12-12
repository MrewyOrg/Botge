//! Exercises bounded parameter validation, PNG decoding guards, error formatting, and Lean spec parity.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Exact discrete option checks and fixture assertions in tests"
)]

use anyhow::Context as _;

use super::*;

#[test]
fn validates_bounded_options_and_error_formatting() -> anyhow::Result<()> {
  assert_eq!(Slices::default().get(), 7);
  let slice_err = Slices::try_from(1)
    .err()
    .context("expected slice low err")?;
  assert_eq!(
    slice_err,
    OutOfRange {
      option: "slices",
      min: 2,
      max: 14,
    }
  );
  assert_eq!(slice_err.to_string(), "Choose slices from 2 to 14.");
  assert_eq!(
    Slices::try_from(15),
    Err(OutOfRange {
      option: "slices",
      min: 2,
      max: 14,
    })
  );
  assert_eq!(Slices::try_from(14).ok().map(Slices::get), Some(14));

  assert_eq!(Horizon::default().get(), 2);
  assert_eq!(
    Horizon::try_from(0),
    Err(OutOfRange {
      option: "horizon",
      min: 1,
      max: 4,
    })
  );
  assert_eq!(
    Horizon::try_from(5),
    Err(OutOfRange {
      option: "horizon",
      min: 1,
      max: 4,
    })
  );
  assert_eq!(Horizon::try_from(4).ok().map(Horizon::get), Some(4));

  assert_eq!(Frequency::parse_option("0.5"), Some(Frequency::Half));
  assert_eq!(Frequency::parse_option("1.0"), Some(Frequency::One));
  assert_eq!(Frequency::parse_option("2"), Some(Frequency::Two));
  assert_eq!(Frequency::parse_option("3"), None);
  assert_eq!(Frequency::Half.as_f64(), 0.5);
  assert_eq!(Frequency::One.as_f64(), 1.0);
  assert_eq!(Frequency::Two.as_f64(), 2.0);
  assert_eq!(Frequency::Half.to_string(), "0.5");
  assert_eq!(Frequency::One.to_string(), "1");
  assert_eq!(Frequency::Two.to_string(), "2");

  assert_eq!(Size::default().get(), 2);
  assert_eq!(RenderMode::default(), RenderMode::Animate);
  assert!(!Diagram::Omit.is_included());
  assert!(Diagram::Include.is_included());
  assert_eq!(
    Size::try_from(0),
    Err(OutOfRange {
      option: "size",
      min: 1,
      max: 4,
    })
  );
  assert_eq!(
    Size::try_from(5),
    Err(OutOfRange {
      option: "size",
      min: 1,
      max: 4,
    })
  );

  assert!(Secret::new("   ").is_none());
  let secret = Secret::new(" top-secret ").context("non-empty secret")?;
  assert_eq!(format!("{secret:?}"), "Secret([redacted])");

  assert_eq!(AnalysisError::Busy.label(), "busy");
  assert_eq!(AnalysisError::Unavailable.label(), "unavailable");
  assert_eq!(AnalysisError::Refused.label(), "refused");
  assert_eq!(AnalysisError::Invalid.label(), "invalid");
  assert_eq!(
    AnalysisError::Busy.to_string(),
    "The analysis sidecar is busy. Try again shortly."
  );
  assert_eq!(
    AnalysisError::Unavailable.to_string(),
    "The analysis sidecar is unavailable."
  );
  assert_eq!(
    AnalysisError::Refused.to_string(),
    "The analysis sidecar refused the request."
  );
  assert_eq!(
    AnalysisError::Invalid.to_string(),
    "The analysis sidecar sent an invalid response."
  );
  Ok(())
}

#[test]
fn validates_diagram_png_encoding_and_limits() -> anyhow::Result<()> {
  let valid = STANDARD.encode(b"\x89PNG\r\n\x1a\nok");
  assert_eq!(decode_diagram_png(&valid)?, b"\x89PNG\r\n\x1a\nok");

  let too_long_b64 = "A".repeat(MAX_DIAGRAM_BYTES.div_ceil(3) * 4 + 8);
  assert_eq!(
    decode_diagram_png(&too_long_b64),
    Err(AnalysisError::Invalid)
  );
  assert_eq!(decode_diagram_png("!!!"), Err(AnalysisError::Invalid));
  assert_eq!(decode_diagram_png(""), Err(AnalysisError::Invalid));

  let not_png = STANDARD.encode(b"GIF89a");
  assert_eq!(decode_diagram_png(&not_png), Err(AnalysisError::Invalid));

  let mut huge_raw = b"\x89PNG\r\n\x1a\n".to_vec();
  huge_raw.resize(MAX_DIAGRAM_BYTES + 1, 0);
  let huge_b64 = STANDARD.encode(huge_raw);
  assert_eq!(decode_diagram_png(&huge_b64), Err(AnalysisError::Invalid));
  Ok(())
}

#[test]
fn domain_bounds_match_lean_spec() -> anyhow::Result<()> {
  // Embedded at compile time so the test does no file I/O under Miri's isolation.
  let spec: serde_json::Value =
    serde_json::from_str(include_str!("../../../../analysis/proofs/spec.json"))?;
  let domain = spec.get("domain").context("missing domain object")?;
  assert_eq!(
    domain
      .get("min_pool_size")
      .and_then(serde_json::Value::as_u64),
    Some(u64::try_from(crate::MIN_POOL_SIZE)?)
  );
  assert_eq!(
    domain
      .get("max_pool_size")
      .and_then(serde_json::Value::as_u64),
    Some(u64::try_from(crate::MAX_POOL_SIZE)?)
  );
  assert_eq!(
    domain.get("min_slices").and_then(serde_json::Value::as_u64),
    Some(u64::from(Slices::MIN))
  );
  assert_eq!(
    domain.get("max_slices").and_then(serde_json::Value::as_u64),
    Some(u64::from(Slices::MAX))
  );
  assert_eq!(
    domain
      .get("default_slices")
      .and_then(serde_json::Value::as_u64),
    Some(u64::from(Slices::default().get()))
  );
  assert_eq!(
    domain
      .get("default_horizon")
      .and_then(serde_json::Value::as_u64),
    Some(u64::from(Horizon::default().get()))
  );
  let horizons: Option<Vec<u64>> = domain
    .get("allowed_horizons")
    .and_then(serde_json::Value::as_array)
    .map(|items| items.iter().filter_map(serde_json::Value::as_u64).collect());
  assert_eq!(horizons, Some(vec![1, 2, 3, 4]));
  assert_eq!(
    domain
      .get("default_frequency")
      .and_then(|val| Frequency::parse_option(&val.to_string())),
    Some(Frequency::default())
  );
  let freqs: Option<Vec<Frequency>> = domain
    .get("allowed_frequencies")
    .and_then(serde_json::Value::as_array)
    .map(|items| {
      items
        .iter()
        .filter_map(|val| Frequency::parse_option(&val.to_string()))
        .collect()
    });
  assert_eq!(
    freqs,
    Some(vec![Frequency::Half, Frequency::One, Frequency::Two])
  );
  Ok(())
}
