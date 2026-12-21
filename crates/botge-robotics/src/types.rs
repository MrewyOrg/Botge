//! Validated parameter types, JSON wire structs, and safe error enums.

use core::{error::Error, fmt};

use base64::{Engine as _, engine::general_purpose::STANDARD};
use serde::{Deserialize, Serialize};

/// Maximum animated or still media payload accepted from the robotics sidecar (2 MiB).
pub(crate) const MAX_MEDIA_BYTES: usize = 2 * 1024 * 1024;

/// Maximum telemetry PNG accepted from the robotics sidecar (128 KiB).
pub(crate) const MAX_DIAGRAM_BYTES: usize = 128 * 1024;

const PNG_MAGIC: [u8; 8] = *b"\x89PNG\r\n\x1a\n";
const WEBP_RIFF: &[u8] = b"RIFF";
const WEBP_MARK: &[u8] = b"WEBP";

/// Provider image scale for rendered compose emotes (`1..=4`, default `2`).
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

/// Whether the sidecar returns an animated WebP or a still PNG strip.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum RenderMode {
  /// Animated WebP of the pick, transit, and place.
  #[default]
  Animate,
  /// Still PNG contact sheet.
  Strip,
}

impl RenderMode {
  /// Wire flag for the sidecar `animate` field.
  #[must_use]
  pub const fn animate(self) -> bool {
    matches!(self, Self::Animate)
  }
}

/// Whether the sidecar should attach the telemetry PNG.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Diagram {
  /// Request `diagram_png_b64`.
  Include,
  /// Leave the diagram field null.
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

/// The robotics sidecar's optional Bearer secret, redacted in [`fmt::Debug`].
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

/// One emote in `POST /v1/compose-rollout`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ComposeItemRequest {
  /// Catalog display name.
  pub name: String,
  /// Draw this tile on the preceding base column.
  pub overlay: bool,
  /// Optional 64×64 static PNG or animated WebP sprite, base64-encoded.
  pub sprite_png_b64: Option<String>,
}

const fn default_request_size() -> u16 {
  2
}

/// Optional quantum metadata rendered onto the telemetry PNG.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct QuantumTelemetryRequest {
  /// Circuit label (e.g. `GHZ-4` or `Bell`).
  pub circuit: String,
  /// Coupling shift level `L` (`1..=6`).
  pub steps: u8,
  /// Pick order executed by the arm.
  pub pick_order: Vec<u8>,
  /// Optional joint-space cost of the QAOA-selected order.
  pub qaoa_cost: Option<f64>,
  /// Optional uniform mean cost across all legal schedules.
  pub uniform_mean_cost: Option<f64>,
  /// Horizontal column nudges in millimeters.
  pub column_nudges_mm: Vec<f64>,
  /// Pitch velocity kick `(dq1, dq2)` in rad/s at `park_regulate` entry.
  pub park_kick_rad_s: [f64; 2],
}

/// JSON request payload sent to `POST /v1/compose-rollout`.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ComposeRolloutRequest {
  /// One to four emotes in compose order.
  pub items: Vec<ComposeItemRequest>,
  /// `true` for animated WebP, `false` for a PNG strip.
  pub animate: bool,
  /// `true` when the telemetry PNG should be returned.
  pub include_diagram: bool,
  /// Output and sprite size scale (`1..=4`, default `2`).
  #[serde(default = "default_request_size")]
  pub size: u16,
  /// Optional legal pick permutation over `0..items.len()`.
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub pick_order: Option<Vec<u8>>,
  /// Optional certified per-column horizontal nudges in meters.
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub column_nudges_m: Option<Vec<f64>>,
  /// Optional certified pitch velocity kick `(dq1, dq2)` in rad/s at `park_regulate` entry.
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub park_kick_rad_s: Option<[f64; 2]>,
  /// Optional quantum telemetry footer metadata for the diagram PNG.
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub quantum_telemetry: Option<QuantumTelemetryRequest>,
}

/// One settled tile in a compose response.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SlotOutcome {
  /// Emote index in the request.
  pub index: u8,
  /// Stage column.
  pub column: u8,
  /// Overlay layer inside the column.
  pub layer: u8,
  /// Whether this tile stacks on the preceding base.
  pub overlay: bool,
  /// Bag pickup point in meters.
  pub bag_xyz: [f64; 3],
  /// Stage placement point in meters.
  pub stage_xyz: [f64; 3],
  /// Simulated resting point in meters.
  pub final_xyz: [f64; 3],
  /// Distance from the planned stage point after settling, in meters.
  pub settle_error_m: f64,
  /// Whether the tile settled inside the placement tolerance.
  pub settled: bool,
}

/// Strictly decoded JSON response from `POST /v1/compose-rollout`.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ComposeRolloutResponse {
  /// Number of stage columns.
  pub num_columns: u8,
  /// One outcome per requested emote.
  pub slots: Vec<SlotOutcome>,
  /// Smallest tool-center clearance above the bag rim, in meters.
  pub min_rim_clearance_m: f64,
  /// Smallest absolute 3×3 Jacobian determinant along the rollout.
  pub min_jacobian_det: f64,
  /// Lyapunov value at the start of the controlled motion.
  pub lyapunov_initial: f64,
  /// Lyapunov value after the motion settles.
  pub lyapunov_final: f64,
  /// Physics steps the sidecar integrated.
  pub sim_steps: u32,
  /// Frames encoded into the returned media.
  pub frame_count: u32,
  /// Pick order executed by the arm.
  pub pick_order: Vec<u8>,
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
/// Returns [`RoboticsError::Invalid`] when decoding fails, the text is too long to be a legal
/// encoding of `limit` bytes, or the decoded payload is empty or larger than `limit`.
pub(crate) fn decode_limited(encoded: &str, limit: usize) -> Result<Vec<u8>, RoboticsError> {
  if encoded.len() > limit.div_ceil(3) * 4 + 4 {
    return Err(RoboticsError::Invalid);
  }
  let bytes = STANDARD
    .decode(encoded)
    .map_err(|_error| RoboticsError::Invalid)?;
  if bytes.is_empty() || bytes.len() > limit {
    return Err(RoboticsError::Invalid);
  }
  Ok(bytes)
}

/// Decodes rollout media that is a non-empty WebP or PNG within [`MAX_MEDIA_BYTES`].
///
/// # Errors
///
/// Returns [`RoboticsError::Invalid`] when the payload is not valid base64, is empty, exceeds
/// [`MAX_MEDIA_BYTES`], or lacks a WebP or PNG signature.
pub(crate) fn decode_media(encoded: &str) -> Result<Vec<u8>, RoboticsError> {
  let bytes = decode_limited(encoded, MAX_MEDIA_BYTES)?;
  let webp = bytes.starts_with(WEBP_RIFF) && bytes.get(8..12) == Some(WEBP_MARK);
  if webp || bytes.starts_with(&PNG_MAGIC) {
    Ok(bytes)
  } else {
    Err(RoboticsError::Invalid)
  }
}

/// Decodes a telemetry PNG within [`MAX_DIAGRAM_BYTES`].
///
/// # Errors
///
/// Returns [`RoboticsError::Invalid`] when the payload is not a PNG inside the size limit.
pub(crate) fn decode_diagram(encoded: &str) -> Result<Vec<u8>, RoboticsError> {
  let bytes = decode_limited(encoded, MAX_DIAGRAM_BYTES)?;
  if bytes.starts_with(&PNG_MAGIC) {
    Ok(bytes)
  } else {
    Err(RoboticsError::Invalid)
  }
}

/// Client-safe failure modes for `/robot-emote`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RoboticsError {
  /// Too many robotics requests are already in flight.
  Busy,
  /// Sidecar unreachable, timed out, or failed with 5xx.
  Unavailable,
  /// Sidecar rejected the request (4xx status).
  Refused,
  /// Sidecar answered with malformed, oversized, or out-of-bounds data.
  Invalid,
}

impl RoboticsError {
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

impl fmt::Display for RoboticsError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(match self {
      Self::Busy => "The robotics sidecar is busy. Try again shortly.",
      Self::Unavailable => "The robotics sidecar is unavailable.",
      Self::Refused => "The robotics sidecar refused the request.",
      Self::Invalid => "The robotics sidecar sent an invalid response.",
    })
  }
}

impl Error for RoboticsError {}

#[cfg(test)]
mod tests;
