//! Validated parameter types, JSON wire structs, PNG checks, and safe error enums.

use core::{error::Error, fmt};

use base64::{Engine as _, engine::general_purpose::STANDARD};
use serde::{Deserialize, Serialize};

/// Maximum PNG payload size accepted from the analysis sidecar (128 KiB).
pub(crate) const MAX_DIAGRAM_BYTES: usize = 131_072;

const PNG_MAGIC: [u8; 8] = *b"\x89PNG\r\n\x1a\n";

/// Number of interior Euclidean time slices (`2..=14`, default `7`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slices(u8);

impl Slices {
  /// Minimum admissible interior slices (`N = 2`).
  pub const MIN: u8 = 2;
  /// Maximum admissible interior slices (`N = 14`, `N + 2 <= 16`).
  pub const MAX: u8 = 14;

  /// Returns the integer slice count `N`.
  #[must_use]
  pub const fn get(self) -> u8 {
    self.0
  }

  /// Returns `N` as `usize`.
  #[must_use]
  pub const fn usize_len(self) -> usize {
    self.0 as usize
  }
}

impl Default for Slices {
  fn default() -> Self {
    Self(7)
  }
}

impl TryFrom<i64> for Slices {
  type Error = OutOfRange;

  /// Accepts `2..=14` without clamping.
  fn try_from(value: i64) -> Result<Self, OutOfRange> {
    u8::try_from(value)
      .ok()
      .filter(|slices| (Self::MIN..=Self::MAX).contains(slices))
      .map(Self)
      .ok_or_else(|| OutOfRange {
        option: "slices",
        min: u16::from(Self::MIN),
        max: u16::from(Self::MAX),
      })
  }
}

/// Euclidean time horizon `T in {1, 2, 3, 4}` (default `2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Horizon(u8);

impl Horizon {
  /// Shortest admissible Euclidean time horizon (`T = 1`).
  pub const MIN: u8 = 1;
  /// Longest admissible Euclidean time horizon (`T = 4`).
  pub const MAX: u8 = 4;

  /// Returns the integer Euclidean horizon `T`.
  #[must_use]
  pub const fn get(self) -> u8 {
    self.0
  }
}

impl Default for Horizon {
  fn default() -> Self {
    Self(2)
  }
}

impl TryFrom<i64> for Horizon {
  type Error = OutOfRange;

  /// Accepts `1..=4` without clamping.
  fn try_from(value: i64) -> Result<Self, OutOfRange> {
    u8::try_from(value)
      .ok()
      .filter(|horizon| (Self::MIN..=Self::MAX).contains(horizon))
      .map(Self)
      .ok_or_else(|| OutOfRange {
        option: "horizon",
        min: u16::from(Self::MIN),
        max: u16::from(Self::MAX),
      })
  }
}

/// Harmonic oscillator frequency `omega in {0.5, 1.0, 2.0}` (default `1.0`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Frequency {
  /// Wide thermal fluctuations (`omega = 0.5`).
  Half,
  /// Canonical harmonic stiffness (`omega = 1.0`).
  #[default]
  One,
  /// Tight localization around the classical saddle (`omega = 2.0`).
  Two,
}

impl Frequency {
  /// Numerical `f64` representation sent to the sidecar.
  #[must_use]
  pub const fn as_f64(self) -> f64 {
    match self {
      Self::Half => 0.5,
      Self::One => 1.0,
      Self::Two => 2.0,
    }
  }

  /// Canonical label string matching Discord choices.
  #[must_use]
  pub const fn label(self) -> &'static str {
    match self {
      Self::Half => "0.5",
      Self::One => "1",
      Self::Two => "2",
    }
  }

  /// Parses an option string into one of the three Lean-certified frequencies.
  #[must_use]
  pub fn parse_option(raw: &str) -> Option<Self> {
    match raw.trim() {
      "0.5" | "0.50" => Some(Self::Half),
      "1" | "1.0" => Some(Self::One),
      "2" | "2.0" => Some(Self::Two),
      _ => None,
    }
  }
}

impl fmt::Display for Frequency {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(self.label())
  }
}

/// Provider image scale for rendered worldline emotes (`1..=4`, default `2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Size(u16);

impl Size {
  /// Smallest provider scale.
  pub const MIN: u16 = 1;
  /// Largest provider scale.
  pub const MAX: u16 = 4;

  /// Returns the bounded provider scale.
  #[must_use]
  pub const fn get(self) -> u16 {
    self.0
  }
}

impl Default for Size {
  fn default() -> Self {
    Self(2)
  }
}

impl TryFrom<i64> for Size {
  type Error = OutOfRange;

  /// Accepts `1..=4` without clamping.
  fn try_from(value: i64) -> Result<Self, OutOfRange> {
    u16::try_from(value)
      .ok()
      .filter(|size| (Self::MIN..=Self::MAX).contains(size))
      .map(Self)
      .ok_or(OutOfRange {
        option: "size",
        min: Self::MIN,
        max: Self::MAX,
      })
  }
}

/// Whether `/path-emote` renders a horizontal worldline strip or animated looping WebP.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum RenderMode {
  /// Horizontal composite strip of all `N + 2` worldline slices.
  Strip,
  /// Animated WebP trajectory with a bottom slice-progress bar.
  #[default]
  Animate,
}

/// Whether `/path-emote` requests a dark-mode worldline & convergence PNG diagram.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Diagram {
  /// Omit the diagnostic PNG diagram.
  #[default]
  Omit,
  /// Request and validate the diagnostic PNG diagram.
  Include,
}

impl Diagram {
  /// Returns `true` when the diagnostic PNG should be requested.
  #[must_use]
  pub const fn is_included(self) -> bool {
    matches!(self, Self::Include)
  }
}

/// An integer command option outside its accepted bounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OutOfRange {
  option: &'static str,
  min: u16,
  max: u16,
}

impl fmt::Display for OutOfRange {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let Self { option, min, max } = self;
    write!(f, "Choose {option} from {min} to {max}.")
  }
}

impl Error for OutOfRange {}

/// The analysis sidecar's optional Bearer secret, redacted in [`fmt::Debug`].
#[derive(Clone, PartialEq, Eq)]
pub struct Secret(String);

impl Secret {
  /// Trims whitespace and returns `None` when blank.
  #[must_use]
  pub fn new(value: &str) -> Option<Self> {
    let value = value.trim();
    (!value.is_empty()).then(|| Self(value.to_owned()))
  }

  /// Exposes the secret for the `Authorization` header only.
  pub(crate) fn expose(&self) -> &str {
    &self.0
  }
}

impl fmt::Debug for Secret {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str("Secret([redacted])")
  }
}

/// JSON request payload sent to `POST /v1/path-integral`.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct PathIntegralRequest {
  pub(crate) pool_size: u16,
  pub(crate) start_index: u16,
  pub(crate) end_index: u16,
  pub(crate) slices: u8,
  pub(crate) horizon: u8,
  pub(crate) omega: f64,
  pub(crate) include_diagram: bool,
}

/// Strictly decoded JSON response from `POST /v1/path-integral`.
#[derive(Clone, Debug, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PathIntegralResponse {
  /// Full discrete index trajectory `(i_0, ..., i_{N+1})`.
  pub trajectory: Vec<u16>,
  /// Left boundary field coordinate `x_a in [-2, 2]`.
  pub start_coord: f64,
  /// Right boundary field coordinate `x_b in [-2, 2]`.
  pub end_coord: f64,
  /// Sampled interior field coordinates `phi_1..phi_N`.
  pub interior_coords: Vec<f64>,
  /// Classical Euclidean saddle coordinates `phi_cl`.
  pub classical_coords: Vec<f64>,
  /// Lattice spacing `a = T / (N + 1)`.
  pub step_size: f64,
  /// Lattice dispersion parameter `kappa`.
  pub dispersion_kappa: f64,
  /// Mehler continuum prefactor ratio `D_N / D_inf`.
  pub prefactor_ratio: f64,
  /// Action evaluated on the classical path `S_N(phi_cl)`.
  pub classical_action: f64,
  /// Action evaluated on the sampled fluctuation `S_N(phi)`.
  pub sample_action: f64,
  /// Exact discrete canonical expectation `<phi(T/2)^2>_N`.
  pub discrete_observable: f64,
  /// Exact continuum canonical expectation `<phi(T/2)^2>_inf`.
  pub continuum_observable: f64,
  /// Optional base64-encoded dark-mode diagnostic PNG (`<= 128 KiB`).
  pub diagram_png_b64: Option<String>,
}

/// Decodes and validates a base64-encoded PNG diagram within [`MAX_DIAGRAM_BYTES`].
///
/// # Errors
///
/// Returns [`AnalysisError::Invalid`] if base64 decoding fails, the payload is empty or exceeds
/// [`MAX_DIAGRAM_BYTES`], or the decoded bytes lack the PNG signature.
pub(crate) fn decode_diagram_png(encoded: &str) -> Result<Vec<u8>, AnalysisError> {
  if encoded.len() > MAX_DIAGRAM_BYTES.div_ceil(3) * 4 + 4 {
    return Err(AnalysisError::Invalid);
  }
  let bytes = STANDARD
    .decode(encoded)
    .map_err(|_error| AnalysisError::Invalid)?;
  if bytes.is_empty() || bytes.len() > MAX_DIAGRAM_BYTES || !bytes.starts_with(&PNG_MAGIC) {
    return Err(AnalysisError::Invalid);
  }
  Ok(bytes)
}

/// Client-safe failure modes for `/path-emote`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AnalysisError {
  /// Too many analysis requests are already in flight.
  Busy,
  /// Sidecar unreachable, timed out, or failed with 5xx.
  Unavailable,
  /// Sidecar rejected the request (4xx status).
  Refused,
  /// Sidecar answered with malformed, oversized, or out-of-bounds data.
  Invalid,
}

impl AnalysisError {
  /// Stable Prometheus metric label for this failure.
  #[must_use]
  pub const fn label(self) -> &'static str {
    match self {
      Self::Busy => "busy",
      Self::Unavailable => "unavailable",
      Self::Refused => "refused",
      Self::Invalid => "invalid",
    }
  }
}

impl fmt::Display for AnalysisError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(match self {
      Self::Busy => "The analysis sidecar is busy. Try again shortly.",
      Self::Unavailable => "The analysis sidecar is unavailable.",
      Self::Refused => "The analysis sidecar refused the request.",
      Self::Invalid => "The analysis sidecar sent an invalid response.",
    })
  }
}

impl Error for AnalysisError {}

#[cfg(test)]
mod tests {
  #![expect(
    clippy::missing_errors_doc,
    clippy::missing_panics_doc,
    reason = "Fixture errors and assertion panics describe test failures"
  )]

  use anyhow::Context as _;

  use super::*;

  #[test]
  fn validates_bounded_options() -> anyhow::Result<()> {
    assert_eq!(Slices::default().get(), 7);
    assert_eq!(
      Slices::try_from(1),
      Err(OutOfRange {
        option: "slices",
        min: 2,
        max: 14,
      })
    );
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

    assert_eq!(Size::default().get(), 2);
    assert_eq!(RenderMode::default(), RenderMode::Animate);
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
    Ok(())
  }

  #[test]
  fn domain_bounds_match_lean_spec() -> anyhow::Result<()> {
    // Embedded at compile time so the test does no file I/O under Miri's isolation.
    let spec: serde_json::Value =
      serde_json::from_str(include_str!("../../../analysis/proofs/spec.json"))?;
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
}
