//! Validated parameter types, JSON wire structs, and safe error enums for `/orbit-emote`.

use core::{error::Error, fmt};

use base64::{Engine as _, engine::general_purpose::STANDARD};
use serde::{Deserialize, Serialize};

/// Maximum animated or still media payload accepted from the orbital sidecar (2 MiB).
pub(crate) const MAX_MEDIA_BYTES: usize = 2 * 1024 * 1024;

/// Maximum telemetry PNG accepted from the orbital sidecar (128 KiB).
pub(crate) const MAX_DIAGRAM_BYTES: usize = 128 * 1024;

const PNG_MAGIC: [u8; 8] = *b"\x89PNG\r\n\x1a\n";
const WEBP_RIFF: &[u8] = b"RIFF";
const WEBP_MARK: &[u8] = b"WEBP";

/// Certified deterministic planar three-body scenarios.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum Scenario {
  /// Equal-mass `1:1:1` chaotic interplay (`L0 = -21/100`, `H0 < 0`).
  #[default]
  #[serde(rename = "classic")]
  Classic,
  /// Burrau `3:4:5` Pythagorean problem at rest (`L0 = 0`, exact `H0 = -769/60`).
  #[serde(rename = "pythagorean")]
  Pythagorean,
  /// Perturbed equal-mass Lagrange equilateral triangle (Gascheau-Routh unstable).
  #[serde(rename = "unstable-lagrange")]
  UnstableLagrange,
}

impl Scenario {
  /// Canonical wire identifier matching `orbital/proofs/spec.json`.
  #[must_use]
  pub const fn as_str(self) -> &'static str {
    match self {
      Self::Classic => "classic",
      Self::Pythagorean => "pythagorean",
      Self::UnstableLagrange => "unstable-lagrange",
    }
  }

  /// Human-readable display label for Discord captions.
  #[must_use]
  pub const fn label(self) -> &'static str {
    match self {
      Self::Classic => "Classic 1:1:1",
      Self::Pythagorean => "Burrau 3:4:5",
      Self::UnstableLagrange => "Unstable Lagrange",
    }
  }

  /// Parses a slash command choice string into a [`Scenario`].
  #[must_use]
  pub fn from_choice(value: &str) -> Option<Self> {
    match value {
      "classic" => Some(Self::Classic),
      "pythagorean" => Some(Self::Pythagorean),
      "unstable-lagrange" => Some(Self::UnstableLagrange),
      _ => None,
    }
  }
}

/// Output resolution and sprite scale tier (`1..=4`, default `2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Size(u16);

impl Size {
  /// Smallest resolution tier.
  pub const MIN: u16 = 1;
  /// Largest resolution tier.
  pub const MAX: u16 = 4;

  /// Returns the bounded scale tier.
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

/// Whether the sidecar returns an animated WebP or a still PNG strip.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum RenderMode {
  /// Animated WebP trajectory playback.
  #[default]
  Animate,
  /// Still 5-panel PNG contact sheet.
  Strip,
}

impl RenderMode {
  /// Wire flag for the sidecar `animate` field.
  #[must_use]
  pub const fn animate(self) -> bool {
    matches!(self, Self::Animate)
  }
}

/// Whether the sidecar should attach the 3-panel telemetry PNG.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Diagram {
  /// Request `diagram_png_b64`.
  Include,
  /// Leave `diagram_png_b64` null.
  #[default]
  Omit,
}

impl Diagram {
  /// Wire flag for the sidecar `include_diagram` field.
  #[must_use]
  pub const fn is_included(self) -> bool {
    matches!(self, Self::Include)
  }
}

/// An option value outside its inclusive bounds.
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

/// The orbital sidecar's optional Bearer secret, redacted in [`fmt::Debug`].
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

/// One emote token in `POST /v1/rollout`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OrbitalItemRequest {
  /// Catalog display name.
  pub name: String,
  /// Stack this sprite on top of the preceding base body.
  pub overlay: bool,
  /// Optional static PNG or animated WebP sprite, base64-encoded.
  pub sprite_png_b64: Option<String>,
}

const fn default_request_size() -> u16 {
  2
}

/// JSON request payload sent to `POST /v1/rollout`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OrbitalRolloutRequest {
  /// Three to six tokens forming exactly three base bodies.
  pub items: Vec<OrbitalItemRequest>,
  /// Fixed deterministic scenario.
  pub scenario: Scenario,
  /// `true` for animated WebP, `false` for a PNG strip.
  pub animate: bool,
  /// `true` when the 3-panel telemetry PNG should be returned.
  pub include_diagram: bool,
  /// Output resolution tier (`1..=4`, default `2`).
  #[serde(default = "default_request_size")]
  pub size: u16,
}

/// Strictly decoded JSON response from `POST /v1/rollout`.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OrbitalRolloutResponse {
  /// Scenario that was integrated.
  pub scenario: Scenario,
  /// Initial Hamiltonian energy `H0`.
  pub initial_energy: f64,
  /// Initial planar angular momentum `L0`.
  pub initial_ang_mom: f64,
  /// Maximum absolute energy drift `|H(t) - H0|` along the rollout.
  pub max_energy_drift: f64,
  /// Maximum absolute angular momentum drift `|L(t) - L0|` along the rollout.
  pub max_ang_mom_drift: f64,
  /// Minimum polar moment of inertia `I(t)` observed.
  pub min_inertia: f64,
  /// Certified Sundman inertia floor `L0^4 / (4 K^2)`.
  pub sundman_floor: f64,
  /// Minimum pairwise separation `min r_ij(t)` observed.
  pub min_separation: f64,
  /// Final finite-time Lyapunov exponent estimate.
  pub final_ftle: f64,
  /// Number of `LogH` Yoshida-4 steps integrated.
  pub sim_steps: u32,
  /// Frames encoded into the returned media.
  pub frame_count: u32,
  /// `image/webp` or `image/png`.
  pub media_mime: String,
  /// Base64-encoded WebP or PNG media.
  pub media_b64: String,
  /// Optional base64-encoded telemetry PNG.
  pub diagram_png_b64: Option<String>,
}

/// Decodes base64 and rejects empty or oversized payloads.
///
/// # Errors
///
/// Returns [`OrbitalError::Invalid`] when decoding fails, the encoded text is oversized, or the
/// decoded payload is empty or exceeds `limit`.
pub(crate) fn decode_limited(encoded: &str, limit: usize) -> Result<Vec<u8>, OrbitalError> {
  if encoded.len() > limit.div_ceil(3) * 4 + 4 {
    return Err(OrbitalError::Invalid);
  }
  let bytes = STANDARD
    .decode(encoded)
    .map_err(|_error| OrbitalError::Invalid)?;
  if bytes.is_empty() || bytes.len() > limit {
    return Err(OrbitalError::Invalid);
  }
  Ok(bytes)
}

/// Decodes rollout media that is a non-empty WebP or PNG within [`MAX_MEDIA_BYTES`].
///
/// # Errors
///
/// Returns [`OrbitalError::Invalid`] when the payload is not valid base64, is empty, exceeds
/// [`MAX_MEDIA_BYTES`], or lacks a WebP or PNG signature.
pub(crate) fn decode_media(encoded: &str) -> Result<Vec<u8>, OrbitalError> {
  let bytes = decode_limited(encoded, MAX_MEDIA_BYTES)?;
  let webp = bytes.starts_with(WEBP_RIFF) && bytes.get(8..12) == Some(WEBP_MARK);
  if webp || bytes.starts_with(&PNG_MAGIC) {
    Ok(bytes)
  } else {
    Err(OrbitalError::Invalid)
  }
}

/// Decodes a telemetry PNG within [`MAX_DIAGRAM_BYTES`].
///
/// # Errors
///
/// Returns [`OrbitalError::Invalid`] when the payload is not a PNG inside the size limit.
pub(crate) fn decode_diagram(encoded: &str) -> Result<Vec<u8>, OrbitalError> {
  let bytes = decode_limited(encoded, MAX_DIAGRAM_BYTES)?;
  if bytes.starts_with(&PNG_MAGIC) {
    Ok(bytes)
  } else {
    Err(OrbitalError::Invalid)
  }
}

/// Client-safe failure modes for `/orbit-emote`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrbitalError {
  /// Too many orbital requests are already in flight.
  Busy,
  /// Sidecar unreachable, timed out, or failed with 5xx.
  Unavailable,
  /// Sidecar rejected the request (4xx status).
  Refused,
  /// Sidecar answered with malformed, oversized, or out-of-bounds data.
  Invalid,
}

impl OrbitalError {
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

impl fmt::Display for OrbitalError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(match self {
      Self::Busy => "The orbital sidecar is busy. Try again shortly.",
      Self::Unavailable => "The orbital sidecar is unavailable.",
      Self::Refused => "The orbital sidecar refused the request.",
      Self::Invalid => "The orbital sidecar sent an invalid response.",
    })
  }
}

impl Error for OrbitalError {}

#[cfg(test)]
mod tests;
