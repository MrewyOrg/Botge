//! Types, strict response verification, and closed-form Talbot math for `POST /v1/talbot`.

use core::fmt;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use serde::{Deserialize, Serialize};

use crate::{QuantumError, Size};

/// Default coordinate-register bit width (`n = 4` → `16×16` torus on `8` qubits).
pub const TALBOT_DEFAULT_BITS: u8 = 4;

/// Default spatial grid side length `N = 2^4 = 16`.
pub const TALBOT_GRID_SIZE: usize = 16;

/// Shots requested per single-frame evaluation (`mode = "frame"`).
pub const TALBOT_FRAME_SHOTS: u32 = 1024;

/// Curated frame count for animated sweeps (`mode = "sweep"`).
pub const TALBOT_SWEEP_FRAMES: usize = 16;

/// Shots requested per frame in animated sweep mode (`16 × 256 = 4,096` total shots).
pub const TALBOT_SWEEP_SHOTS_PER_FRAME: u32 = 256;

/// Largest allowed encoded PNG media payload (`1 MiB`).
pub const MAX_TALBOT_PNG_BYTES: usize = 1024 * 1024;

/// Largest allowed encoded animated WebP payload (`2 MiB`).
pub const MAX_TALBOT_WEBP_BYTES: usize = 2 * 1024 * 1024;

/// Largest allowed encoded 1D marginal carpet PNG (`128 KiB`).
pub const MAX_TALBOT_DIAGRAM_BYTES: usize = 128 * 1024;

/// Tolerance when cross-checking reported `pr_2d` and `entropy_2d` against raw counts.
const METRIC_TOL: f64 = 1e-5;

const PNG_MAGIC: &[u8] = b"\x89PNG\r\n\x1a\n";
const WEBP_RIFF: &[u8] = b"RIFF";
const WEBP_MARK: &[u8] = b"WEBP";

/// Curated Discord autocomplete choices for `/quantum-emote talbot`'s `tau` option.
pub const CURATED_TAU_CHOICES: &[(&str, &str)] = &[
  ("0 (integer revival 1x1)", "0"),
  ("1/32 (fine dispersion)", "1/32"),
  ("1/16 (MUB flat dispersion)", "1/16"),
  ("1/8 (dyadic revival 4x4)", "1/8"),
  ("1/4 (dyadic revival 2x2)", "1/4"),
  ("3/8 (dyadic revival 4x4)", "3/8"),
  ("1/2 (half-period shift 1x1)", "1/2"),
  ("3/4 (dyadic revival 2x2)", "3/4"),
  ("7/8 (dyadic revival 4x4)", "7/8"),
  ("1/3 (non-dyadic certified)", "1/3"),
  ("1/5 (non-dyadic certified)", "1/5"),
  ("1/7 (non-dyadic zero-free)", "1/7"),
  ("1/10 (non-dyadic certified)", "1/10"),
];

/// A validated dimensionless Talbot evolution time `tau ∈ [0, 1]`.
#[derive(Clone, Debug, PartialEq)]
pub struct TalbotTau {
  label: String,
  value: f64,
}

impl TalbotTau {
  /// Parses a fraction `p/q` or decimal string strictly inside `[0.0, 1.0]`.
  ///
  /// # Errors
  ///
  /// Returns a user-safe message if the input is empty, non-finite, malformed, or outside `[0, 1]`.
  pub fn parse(raw: &str) -> Result<Self, &'static str> {
    let trimmed = raw.trim();
    if trimmed.is_empty() || trimmed.len() > 24 {
      return Err("Choose tau as a fraction (like 1/4) or decimal from 0 to 1.");
    }
    let value = if let Some((num_str, den_str)) = trimmed.split_once('/') {
      let num: u64 = num_str
        .trim()
        .parse()
        .map_err(|_error| "Choose tau as a fraction (like 1/4) or decimal from 0 to 1.")?;
      let den: u64 = den_str
        .trim()
        .parse()
        .map_err(|_error| "Choose tau as a fraction (like 1/4) or decimal from 0 to 1.")?;
      if den == 0 || num > den {
        return Err("Choose tau as a fraction p/q with q > 0 and 0 <= p <= q.");
      }
      #[expect(
        clippy::cast_precision_loss,
        reason = "User-entered small rationals convert directly to IEEE 754 f64"
      )]
      {
        num as f64 / den as f64
      }
    } else {
      trimmed
        .parse::<f64>()
        .map_err(|_error| "Choose tau as a fraction (like 1/4) or decimal from 0 to 1.")?
    };
    if !value.is_finite() || !(0.0..=1.0).contains(&value) {
      return Err("Choose tau between 0 and 1.");
    }
    Ok(Self {
      label: trimmed.to_owned(),
      value,
    })
  }

  /// Display label preserved from the user input or canonical fraction.
  #[must_use]
  pub fn label(&self) -> &str {
    &self.label
  }

  /// Numeric evolution time `tau ∈ [0, 1]`.
  #[must_use]
  pub const fn value(&self) -> f64 {
    self.value
  }
}

/// Rendering mode for `/quantum-emote talbot`.
#[derive(Clone, Debug, PartialEq)]
pub enum TalbotMode {
  /// Single fixed `tau` (`1,024` shots, PNG output).
  Frame(TalbotTau),
  /// Animated 16-frame sweep across `[0, 1]` (`4,096` shots, WebP output).
  Sweep,
}

impl TalbotMode {
  /// Wire representation expected by `POST /v1/talbot`.
  #[must_use]
  pub const fn as_wire(&self) -> &'static str {
    match self {
      Self::Frame(_) => "frame",
      Self::Sweep => "sweep",
    }
  }
}

/// Whether to attach the Q#-measured 1D marginal Talbot carpet PNG.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Diagram {
  /// Do not generate or attach a marginal carpet PNG (default).
  #[default]
  Omit,
  /// Attach the dark-mode 1D marginal carpet PNG (`<= 128 KiB`).
  Include,
}

impl Diagram {
  /// Converts to the wire boolean sent to `POST /v1/talbot`.
  #[must_use]
  pub const fn as_bool(self) -> bool {
    matches!(self, Self::Include)
  }
}

/// Validated configuration for one `/quantum-emote talbot` call.
#[derive(Clone, Debug, PartialEq)]
pub struct TalbotConfig {
  /// Fixed frame or animated sweep.
  pub mode: TalbotMode,
  /// Coordinate-register width (`bits = 4` → `16×16` grid).
  pub bits: u8,
  /// Optional 1D marginal carpet attachment.
  pub diagram: Diagram,
  /// Output canvas scale (`1..=4`).
  pub size: Size,
}

impl Default for TalbotConfig {
  fn default() -> Self {
    Self {
      mode: TalbotMode::Sweep,
      bits: TALBOT_DEFAULT_BITS,
      diagram: Diagram::Omit,
      size: Size::default(),
    }
  }
}

/// JSON request body for `POST /v1/talbot`.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct TalbotRequest {
  pub(crate) mode: &'static str,
  #[serde(skip_serializing_if = "Option::is_none")]
  pub(crate) tau: Option<f64>,
  #[serde(skip_serializing_if = "Option::is_none")]
  pub(crate) tau_label: Option<String>,
  pub(crate) bits: u8,
  pub(crate) emote_name: String,
  #[serde(skip_serializing_if = "Option::is_none")]
  pub(crate) sprite_b64: Option<String>,
  pub(crate) diagram: bool,
  pub(crate) size: u16,
}

/// Raw Q#-measured histogram and empirical summary for one `tau` frame.
#[derive(Clone, Debug, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TalbotFrameCounts {
  /// Display label for `tau`.
  pub tau_label: String,
  /// Numeric evolution time `tau ∈ [0, 1]`.
  pub tau: f64,
  /// Total shots accumulated in this frame.
  pub shots: u32,
  /// Marginal counts along `x` (`len == grid_size`).
  pub x_counts: Vec<u32>,
  /// Marginal counts along `y` (`len == grid_size`).
  pub y_counts: Vec<u32>,
  /// Row-major `grid[y][x]` joint counts (`grid_size × grid_size`).
  pub grid: Vec<Vec<u32>>,
  /// Empirical 2D participation ratio `PR₂ = 1 / Σ p(x,y)²`.
  pub pr_2d: f64,
  /// Empirical 2D Shannon entropy `H₂` in bits.
  pub entropy_2d: f64,
  /// Empirical mutual information `I(X; Y)` in bits.
  pub bell_mi_bits: f64,
  /// Classified revival regime string.
  pub regime: String,
}

/// JSON response body returned by `POST /v1/talbot`.
#[derive(Clone, Debug, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TalbotResponse {
  /// `"frame"` or `"sweep"`.
  pub mode: String,
  /// Total simulated qubits (`2 * bits`).
  pub qubits: u8,
  /// Spatial grid side length (`2^bits`).
  pub grid_size: usize,
  /// Total Q# shots measured across all frames.
  pub total_shots: u32,
  /// Measured frame payloads.
  pub frames: Vec<TalbotFrameCounts>,
  /// Media MIME type (`"image/png"` or `"image/webp"`).
  pub media_mime: String,
  /// Standard base64-encoded image bytes.
  pub media_b64: String,
  /// Optional standard base64-encoded 1D marginal carpet PNG.
  pub diagram_png_b64: Option<String>,
}

/// Verified Talbot plan that constructs requests and strictly checks sidecar responses.
#[derive(Clone, Debug, PartialEq)]
pub struct TalbotPlan {
  emote_name: String,
  config: TalbotConfig,
}

impl TalbotPlan {
  /// Creates a plan for `emote_name` under `config`.
  #[must_use]
  pub const fn new(emote_name: String, config: TalbotConfig) -> Self {
    Self { emote_name, config }
  }

  /// Builds the wire request, optionally base64-encoding the fetched emote sprite bytes.
  #[must_use]
  pub fn request(&self, sprite_bytes: Option<&[u8]>) -> TalbotRequest {
    let (tau, tau_label) = match &self.config.mode {
      TalbotMode::Frame(selected) => (Some(selected.value()), Some(selected.label().to_owned())),
      TalbotMode::Sweep => (None, None),
    };
    TalbotRequest {
      mode: self.config.mode.as_wire(),
      tau,
      tau_label,
      bits: self.config.bits,
      emote_name: self.emote_name.clone(),
      sprite_b64: sprite_bytes.map(|raw| STANDARD.encode(raw)),
      diagram: self.config.diagram.as_bool(),
      size: self.config.size.get(),
    }
  }

  /// Strictly verifies shape, shot sums, recomputed metrics, base64, magic bytes, and caps.
  ///
  /// # Errors
  ///
  /// Returns [`QuantumError::Invalid`] if any field mismatches the plan or fails integrity checks.
  pub fn resolve(&self, response: TalbotResponse) -> Result<VerifiedTalbot, QuantumError> {
    let expected_grid = 1usize << self.config.bits;
    let expected_qubits = self.config.bits.saturating_mul(2);
    let (expected_frames, expected_shots, expected_mime, max_media_bytes) = match self.config.mode {
      TalbotMode::Frame(_) => (1, TALBOT_FRAME_SHOTS, "image/png", MAX_TALBOT_PNG_BYTES),
      TalbotMode::Sweep => (
        TALBOT_SWEEP_FRAMES,
        16_u32 * TALBOT_SWEEP_SHOTS_PER_FRAME,
        "image/webp",
        MAX_TALBOT_WEBP_BYTES,
      ),
    };
    if response.mode != self.config.mode.as_wire()
      || response.qubits != expected_qubits
      || response.grid_size != expected_grid
      || response.frames.len() != expected_frames
      || response.total_shots != expected_shots
      || response.media_mime != expected_mime
    {
      return Err(QuantumError::Invalid);
    }

    let shots_per_frame = match self.config.mode {
      TalbotMode::Frame(_) => TALBOT_FRAME_SHOTS,
      TalbotMode::Sweep => TALBOT_SWEEP_SHOTS_PER_FRAME,
    };
    for frame in &response.frames {
      verify_frame(frame, expected_grid, shots_per_frame)?;
    }

    let media = STANDARD
      .decode(&response.media_b64)
      .map_err(|_error| QuantumError::Invalid)?;
    if media.len() > max_media_bytes || !matches_mime(&media, expected_mime) {
      return Err(QuantumError::Invalid);
    }

    let diagram_png = match (self.config.diagram, response.diagram_png_b64) {
      (Diagram::Omit, None) => None,
      (Diagram::Include, Some(b64)) => {
        let png = STANDARD
          .decode(&b64)
          .map_err(|_error| QuantumError::Invalid)?;
        if png.len() > MAX_TALBOT_DIAGRAM_BYTES || !png.starts_with(PNG_MAGIC) {
          return Err(QuantumError::Invalid);
        }
        Some(png)
      }
      _ => return Err(QuantumError::Invalid),
    };

    Ok(VerifiedTalbot {
      emote_name: self.emote_name.clone(),
      mode: self.config.mode.clone(),
      qubits: response.qubits,
      grid_size: response.grid_size,
      total_shots: response.total_shots,
      frames: response.frames,
      media,
      media_mime: expected_mime,
      diagram_png,
    })
  }
}

fn matches_mime(bytes: &[u8], mime: &str) -> bool {
  match mime {
    "image/png" => bytes.starts_with(PNG_MAGIC),
    "image/webp" => bytes.starts_with(WEBP_RIFF) && bytes.get(8..12) == Some(WEBP_MARK),
    _ => false,
  }
}

/// Verifies dimensions, marginal sums, total shots, and recomputed `PR₂` / `H₂` for one frame.
///
/// # Errors
///
/// Returns [`QuantumError::Invalid`] if any count, sum, or summary metric disagrees.
fn verify_frame(
  frame: &TalbotFrameCounts,
  grid_size: usize,
  expected_shots: u32,
) -> Result<(), QuantumError> {
  if !frame.tau.is_finite()
    || !(0.0..=1.0).contains(&frame.tau)
    || frame.shots != expected_shots
    || frame.x_counts.len() != grid_size
    || frame.y_counts.len() != grid_size
    || frame.grid.len() != grid_size
    || !frame.pr_2d.is_finite()
    || !frame.entropy_2d.is_finite()
    || !frame.bell_mi_bits.is_finite()
  {
    return Err(QuantumError::Invalid);
  }
  let mut col_sums = vec![0u32; grid_size];
  let mut total = 0u64;
  let mut sum_p_sq = 0.0_f64;
  let mut entropy = 0.0_f64;
  let inv_total = 1.0_f64 / f64::from(expected_shots);
  for (row_idx, row) in frame.grid.iter().enumerate() {
    if row.len() != grid_size {
      return Err(QuantumError::Invalid);
    }
    let mut row_sum = 0u32;
    for (col_idx, &count) in row.iter().enumerate() {
      row_sum = row_sum.checked_add(count).ok_or(QuantumError::Invalid)?;
      let col = col_sums.get_mut(col_idx).ok_or(QuantumError::Invalid)?;
      *col = col.checked_add(count).ok_or(QuantumError::Invalid)?;
      total = total
        .checked_add(u64::from(count))
        .ok_or(QuantumError::Invalid)?;
      if count > 0 {
        let p = f64::from(count) * inv_total;
        sum_p_sq = p.mul_add(p, sum_p_sq);
        entropy = (-p).mul_add(p.log2(), entropy);
      }
    }
    if frame.y_counts.get(row_idx) != Some(&row_sum) {
      return Err(QuantumError::Invalid);
    }
  }
  if col_sums != frame.x_counts || total != u64::from(expected_shots) {
    return Err(QuantumError::Invalid);
  }
  let pr_2d = 1.0_f64 / sum_p_sq;
  if (frame.pr_2d - pr_2d).abs() > METRIC_TOL || (frame.entropy_2d - entropy).abs() > METRIC_TOL {
    return Err(QuantumError::Invalid);
  }
  Ok(())
}

/// Verified Q#-measured Talbot media ready for Discord upload.
#[derive(Clone, Debug, PartialEq)]
pub struct VerifiedTalbot {
  emote_name: String,
  mode: TalbotMode,
  qubits: u8,
  grid_size: usize,
  total_shots: u32,
  frames: Vec<TalbotFrameCounts>,
  media: Vec<u8>,
  media_mime: &'static str,
  diagram_png: Option<Vec<u8>>,
}

impl VerifiedTalbot {
  /// Encoded PNG or WebP media bytes.
  #[must_use]
  pub fn media(&self) -> &[u8] {
    &self.media
  }

  /// Upload filename matching the verified MIME type.
  #[must_use]
  pub const fn filename(&self) -> &'static str {
    if matches!(self.media_mime.as_bytes(), b"image/webp") {
      "talbot-emote.webp"
    } else {
      "talbot-emote.png"
    }
  }

  /// Optional verified 1D marginal carpet PNG bytes.
  #[must_use]
  pub fn diagram_png(&self) -> Option<&[u8]> {
    self.diagram_png.as_deref()
  }

  /// Measured frame payloads.
  #[must_use]
  pub fn frames(&self) -> &[TalbotFrameCounts] {
    &self.frames
  }
}

impl fmt::Display for VerifiedTalbot {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match (&self.mode, self.frames.first()) {
      (TalbotMode::Frame(tau), Some(frame)) => write!(
        f,
        "`{}` settled into a Talbot revival at `τ = {}` ({} qubits, {}×{}, {} shots) · PR₂ = `{:.2}`, H₂ = `{:.2}` bits · {}...",
        self.emote_name,
        tau.label(),
        self.qubits,
        self.grid_size,
        self.grid_size,
        self.total_shots,
        frame.pr_2d,
        frame.entropy_2d,
        frame.regime,
      ),
      _ => write!(
        f,
        "Let `{}` sweep across `τ ∈ [0, 1]` ({} frames, {} qubits, {}×{}, {} shots)...",
        self.emote_name,
        self.frames.len(),
        self.qubits,
        self.grid_size,
        self.grid_size,
        self.total_shots,
      ),
    }
  }
}

/// Closed-form 1D discrete Talbot probability `P₁(τ; y) = |N⁻¹ Σ_m exp(2πi(my/N - τm²))|²`.
#[must_use]
#[expect(
  clippy::cast_precision_loss,
  reason = "Small torus grid indices (N <= 64) convert losslessly to IEEE 754 f64"
)]
pub fn talbot_prob_1d_exact(grid_size: usize, tau: f64, y: usize) -> f64 {
  let n_f = grid_size as f64;
  let two_pi = core::f64::consts::TAU;
  let mut re = 0.0_f64;
  let mut im = 0.0_f64;
  for m in 0..grid_size {
    let m_f = m as f64;
    let phase = two_pi * m_f.mul_add(y as f64 / n_f, -(tau * m_f * m_f));
    let (s, c) = phase.sin_cos();
    re += c;
    im += s;
  }
  re.mul_add(re, im * im) / (n_f * n_f)
}

/// Closed-form separable 2D participation ratio `PR₂(τ) = PR₁(τ)²`.
#[must_use]
pub fn talbot_pr_2d_exact(grid_size: usize, tau: f64) -> f64 {
  let sum_sq: f64 = (0..grid_size)
    .map(|y| {
      let p = talbot_prob_1d_exact(grid_size, tau, y);
      p * p
    })
    .sum();
  let pr_1d = 1.0_f64 / sum_sq;
  pr_1d * pr_1d
}

/// Closed-form separable 2D Shannon entropy `H₂(τ) = 2 H₁(τ)` in bits.
#[must_use]
pub fn talbot_entropy_2d_exact(grid_size: usize, tau: f64) -> f64 {
  let h_1d: f64 = (0..grid_size)
    .map(|y| {
      let p = talbot_prob_1d_exact(grid_size, tau, y);
      if p > 1e-18 { -p * p.log2() } else { 0.0 }
    })
    .sum();
  2.0_f64 * h_1d
}

#[cfg(test)]
mod tests;
