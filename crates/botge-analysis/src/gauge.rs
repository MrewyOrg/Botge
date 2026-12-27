//! `/gauge-emote mosaic`: certified 2D `SU(3)` couplings, mosaic shapes, and the plaquette
//! verifier.
//!
//! In planar axial gauge the plaquettes of a 2D Wilson lattice are independent, each with density
//! `∝ exp((β/3) Re Tr U)` against Haar measure, so the sidecar samples them exactly. Every
//! plaquette's normalized trace `w = Re Tr U / 3 ∈ [-1/2, 1]` snaps to a pool emote through the
//! nearest-grid projection `π^SU_M`. [`MosaicPlan::resolve`] re-checks each sampled matrix
//! (unitary, unit determinant, trace matching its eigenphases), every projection bit for bit, and
//! the ordered loop product before any tile reaches rendering.

use core::fmt;

use botge_domain::emotes::Emote;
use serde::{Deserialize, Serialize};

use crate::{AnalysisError, Pool, physics::close};

/// Lower end of the normalized trace domain (the Steiner deltoid's real extent).
const TRACE_MIN: f64 = -0.5;
/// Upper end of the normalized trace domain (`U = I`).
const TRACE_MAX: f64 = 1.0;
/// Trace domain width `TRACE_MAX - TRACE_MIN`.
const TRACE_SPAN: f64 = 1.5;

/// One of the nine Lean-certified exact couplings `β` of the 2D `SU(3)` tier.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Coupling {
  /// `β = 1/2`, deep strong coupling.
  Half,
  /// `β = 1`.
  One,
  /// `β = 2`.
  Two,
  /// `β = 3`.
  Three,
  /// `β = 4`.
  Four,
  /// `β = 6`, the certified default.
  #[default]
  Six,
  /// `β = 9`.
  Nine,
  /// `β = 12`.
  Twelve,
  /// `β = 18`, the weakest certified coupling.
  Eighteen,
}

impl Coupling {
  /// Every certified coupling in increasing order.
  pub const ALL: [Self; 9] = [
    Self::Half,
    Self::One,
    Self::Two,
    Self::Three,
    Self::Four,
    Self::Six,
    Self::Nine,
    Self::Twelve,
    Self::Eighteen,
  ];

  /// Exact rational coupling `(β_num, β_den)`.
  #[must_use]
  pub const fn ratio(self) -> (u8, u8) {
    match self {
      Self::Half => (1, 2),
      Self::One => (1, 1),
      Self::Two => (2, 1),
      Self::Three => (3, 1),
      Self::Four => (4, 1),
      Self::Six => (6, 1),
      Self::Nine => (9, 1),
      Self::Twelve => (12, 1),
      Self::Eighteen => (18, 1),
    }
  }

  /// Canonical option label (`"1/2"`, `"1"`, …, `"18"`).
  #[must_use]
  pub const fn label(self) -> &'static str {
    match self {
      Self::Half => "1/2",
      Self::One => "1",
      Self::Two => "2",
      Self::Three => "3",
      Self::Four => "4",
      Self::Six => "6",
      Self::Nine => "9",
      Self::Twelve => "12",
      Self::Eighteen => "18",
    }
  }

  /// Parses a certified coupling from its label or decimal form.
  #[must_use]
  pub fn parse_option(raw: &str) -> Option<Self> {
    let raw = raw.trim();
    Self::ALL
      .into_iter()
      .find(|coupling| coupling.label() == raw || (raw == "0.5" && *coupling == Self::Half))
  }

  /// Kernel-checked `10⁻⁶` interval around `u_{1,0}(β) = ⟨Re Tr U / 3⟩` (`tab:su3-evaluated`).
  #[must_use]
  pub fn mean_trace(self) -> (f64, f64) {
    let (low, high) = match self {
      Self::Half => (28_931, 28_932),
      Self::One => (60_126, 60_127),
      Self::Two => (128_627, 128_628),
      Self::Three => (203_075, 203_076),
      Self::Four => (279_619, 279_620),
      Self::Six => (422_531, 422_532),
      Self::Nine => (580_375, 580_376),
      Self::Twelve => (677_672, 677_673),
      Self::Eighteen => (781_847, 781_848),
    };
    (micro(low), micro(high))
  }
}

impl fmt::Display for Coupling {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(self.label())
  }
}

/// Converts a `10⁻⁶`-scaled certificate bound to `f64`.
pub(crate) fn micro(scaled: u32) -> f64 {
  f64::from(scaled) / 1e6
}

/// A rectangular `L_r × L_t` mosaic (`2..=6` each, at most 30 plaquettes; default `4 × 4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
  width: u8,
  height: u8,
}

impl Shape {
  /// Shortest side.
  pub const MIN_SIDE: u8 = 2;
  /// Longest side.
  pub const MAX_SIDE: u8 = 6;
  /// Most plaquettes in one mosaic; composition renders at most 32 inputs.
  pub const MAX_TILES: u8 = 30;

  /// Validates an `L_r × L_t` shape against the side bounds and the tile cap.
  ///
  /// # Errors
  ///
  /// Returns [`ShapeError::Side`] for a side outside `2..=6` and [`ShapeError::TooManyTiles`]
  /// when `width × height` exceeds [`Self::MAX_TILES`].
  pub fn new(width: i64, height: i64) -> Result<Self, ShapeError> {
    let side = |value: i64, option: &'static str| {
      u8::try_from(value)
        .ok()
        .filter(|side| (Self::MIN_SIDE..=Self::MAX_SIDE).contains(side))
        .ok_or(ShapeError::Side(option))
    };
    let (width, height) = (side(width, "width")?, side(height, "height")?);
    if u16::from(width) * u16::from(height) > u16::from(Self::MAX_TILES) {
      return Err(ShapeError::TooManyTiles { width, height });
    }
    Ok(Self { width, height })
  }

  /// Plaquettes per row (`L_r`).
  #[must_use]
  pub const fn width(self) -> u8 {
    self.width
  }

  /// Rows of plaquettes (`L_t`).
  #[must_use]
  pub const fn height(self) -> u8 {
    self.height
  }

  /// Plaquette count `L_r L_t`, which is also the loop's area.
  #[must_use]
  pub const fn tiles(self) -> usize {
    self.width as usize * self.height as usize
  }
}

impl Default for Shape {
  fn default() -> Self {
    Self {
      width: 4,
      height: 4,
    }
  }
}

/// Why a requested mosaic shape is outside the certified, renderable domain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShapeError {
  /// `width` or `height` lies outside `2..=6`.
  Side(&'static str),
  /// The shape has more than [`Shape::MAX_TILES`] plaquettes.
  TooManyTiles {
    /// Requested width.
    width: u8,
    /// Requested height.
    height: u8,
  },
}

impl fmt::Display for ShapeError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::Side(option) => write!(
        f,
        "Choose {option} from {} to {}.",
        Shape::MIN_SIDE,
        Shape::MAX_SIDE
      ),
      Self::TooManyTiles { width, height } => write!(
        f,
        "A mosaic holds at most {} plaquettes; {width} × {height} needs {}. Try 6 × 5.",
        Shape::MAX_TILES,
        u16::from(*width) * u16::from(*height)
      ),
    }
  }
}

impl core::error::Error for ShapeError {}

/// Validated mosaic options.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MosaicConfig {
  /// Lattice shape `L_r × L_t`.
  pub shape: Shape,
  /// Certified coupling `β`.
  pub coupling: Coupling,
}

/// JSON request payload sent to `POST /v1/wilson`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct WilsonRequest {
  pub(crate) pool_size: u16,
  pub(crate) width: u8,
  pub(crate) height: u8,
  pub(crate) beta_num: u8,
  pub(crate) beta_den: u8,
}

/// One sampled plaquette as the sidecar reports it.
#[derive(Clone, Debug, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PlaquetteSample {
  /// Eigenphases `(θ₁, θ₂)`; the third is `-(θ₁ + θ₂)`.
  pub phases: [f64; 2],
  /// Normalized real trace `w = Re Tr U / 3`.
  pub trace: f64,
  /// The `SU(3)` matrix as `[row][column][re, im]`.
  pub matrix: [[[f64; 2]; 3]; 3],
}

/// Strictly decoded JSON response from `POST /v1/wilson`.
#[derive(Clone, Debug, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WilsonResponse {
  /// Row-major pool indices, one per plaquette.
  pub tiles: Vec<u16>,
  /// Sampled plaquettes in the same order.
  pub plaquettes: Vec<PlaquetteSample>,
  /// `Tr W` of the ordered product of all plaquettes, as `[re, im]`.
  pub loop_trace: [f64; 2],
  /// Mean normalized trace over the mosaic.
  pub mean_trace: f64,
}

/// A pool and mosaic options ready for one `/v1/wilson` request.
#[derive(Clone, Debug)]
pub struct MosaicPlan<'a> {
  pool: Pool<'a>,
  config: MosaicConfig,
}

impl<'a> MosaicPlan<'a> {
  /// Pairs a name-ordered pool with validated mosaic options.
  #[must_use]
  pub const fn new(pool: Pool<'a>, config: MosaicConfig) -> Self {
    Self { pool, config }
  }

  /// Builds the sidecar request.
  #[must_use]
  pub fn request(&self) -> WilsonRequest {
    let (beta_num, beta_den) = self.config.coupling.ratio();
    WilsonRequest {
      pool_size: self.pool.len(),
      width: self.config.shape.width,
      height: self.config.shape.height,
      beta_num,
      beta_den,
    }
  }

  /// Verifies a sidecar answer and maps its tiles onto pool emotes.
  ///
  /// # Errors
  ///
  /// Returns [`AnalysisError::Invalid`] when the shape is wrong, a value is not finite, a
  /// matrix is not special unitary or disagrees with its eigenphases, a tile is not the projection
  /// of its trace, or the loop trace or mean is not the product or average of the plaquettes.
  pub fn resolve(&self, response: &WilsonResponse) -> Result<Mosaic<'a>, AnalysisError> {
    let tiles = self.config.shape.tiles();
    if response.tiles.len() != tiles || response.plaquettes.len() != tiles {
      return Err(AnalysisError::Invalid);
    }
    let pool_size = self.pool.len();
    let mut product = Matrix::IDENTITY;
    let mut sum = 0.0;
    for (&tile, plaquette) in response.tiles.iter().zip(&response.plaquettes) {
      let matrix = Matrix::from_sample(plaquette).ok_or(AnalysisError::Invalid)?;
      if tile >= pool_size
        || !trace_projects_to(pool_size, plaquette.trace, tile)
        || !matrix.matches(plaquette)
      {
        return Err(AnalysisError::Invalid);
      }
      product = product.mul(&matrix);
      sum += plaquette.trace;
    }
    let [re, im] = response.loop_trace;
    let loop_trace = product.trace();
    #[expect(
      clippy::cast_precision_loss,
      reason = "At most 30 plaquettes, exactly representable"
    )]
    let mean = sum / tiles as f64;
    let loop_matches =
      re.is_finite() && im.is_finite() && close(re, loop_trace.re) && close(im, loop_trace.im);
    let mean_matches = response.mean_trace.is_finite() && close(response.mean_trace, mean);
    if !(loop_matches && mean_matches) {
      return Err(AnalysisError::Invalid);
    }
    let emotes = response
      .tiles
      .iter()
      .map(|&tile| self.pool.get(usize::from(tile)))
      .collect::<Option<Vec<_>>>()
      .ok_or(AnalysisError::Invalid)?;
    Ok(Mosaic {
      emotes,
      config: self.config,
      mean_trace: mean,
      loop_trace: re,
    })
  }
}

/// A verified plaquette mosaic ready for rendering.
#[derive(Clone, Debug)]
pub struct Mosaic<'a> {
  emotes: Vec<&'a Emote>,
  config: MosaicConfig,
  mean_trace: f64,
  loop_trace: f64,
}

impl<'a> Mosaic<'a> {
  /// Tile emotes in row-major order.
  #[must_use]
  pub fn emotes(&self) -> &[&'a Emote] {
    &self.emotes
  }

  /// The mosaic's shape.
  #[must_use]
  pub const fn shape(&self) -> Shape {
    self.config.shape
  }
}

impl fmt::Display for Mosaic<'_> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let MosaicConfig { shape, coupling } = self.config;
    let (low, high) = coupling.mean_trace();
    let area = i32::try_from(shape.tiles()).unwrap_or(i32::MAX);
    let exact_loop = f64::midpoint(low.powi(area), high.powi(area));
    write!(
      f,
      "Sampled an **SU(3) plaquette mosaic** · β = {coupling} · {} × {} plaquettes...\n\
       Mean plaquette w̄ = {:.4} (exact ⟨w⟩ = u₁,₀(β) ∈ ({low:.6}, {high:.6}))\n\
       Wilson loop Re Tr W / 3 = {:.4} (exact ⟨Re Tr W⟩ / 3 = u₁,₀(β)^{area} ≈ {exact_loop:.3e})",
      shape.width,
      shape.height,
      self.mean_trace,
      self.loop_trace / 3.0,
    )
  }
}

/// Whether `π^SU_M(trace)` lands on `index`, repeating the sidecar's arithmetic.
fn trace_projects_to(pool_size: u16, trace: f64, index: u16) -> bool {
  if !trace.is_finite() {
    return false;
  }
  let clamped = trace.clamp(TRACE_MIN, TRACE_MAX);
  // Adding one half before `floor` rounds to the nearest grid index, as `π^SU_M` does.
  let scaled = (clamped - TRACE_MIN) * f64::from(pool_size.saturating_sub(1)) / TRACE_SPAN + 0.5;
  let index = f64::from(index);
  index <= scaled && scaled < index + 1.0
}

/// A complex number with just the operations the verifier needs.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Complex {
  re: f64,
  im: f64,
}

impl Complex {
  const ZERO: Self = Self { re: 0.0, im: 0.0 };
  const ONE: Self = Self { re: 1.0, im: 0.0 };

  /// `e^{iθ}`.
  fn phase(theta: f64) -> Self {
    let (im, re) = theta.sin_cos();
    Self { re, im }
  }

  fn add(self, other: Self) -> Self {
    Self {
      re: self.re + other.re,
      im: self.im + other.im,
    }
  }

  fn sub(self, other: Self) -> Self {
    Self {
      re: self.re - other.re,
      im: self.im - other.im,
    }
  }

  fn mul(self, other: Self) -> Self {
    Self {
      re: self.re.mul_add(other.re, -self.im * other.im),
      im: self.re.mul_add(other.im, self.im * other.re),
    }
  }

  const fn conj(self) -> Self {
    Self {
      re: self.re,
      im: -self.im,
    }
  }

  fn near(self, other: Self) -> bool {
    close(self.re, other.re) && close(self.im, other.im)
  }
}

/// A `3 × 3` complex matrix.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Matrix([[Complex; 3]; 3]);

impl Matrix {
  const IDENTITY: Self = Self([
    [Complex::ONE, Complex::ZERO, Complex::ZERO],
    [Complex::ZERO, Complex::ONE, Complex::ZERO],
    [Complex::ZERO, Complex::ZERO, Complex::ONE],
  ]);

  /// Reads a sample's matrix, refusing non-finite entries or eigenphases outside `[-π, π]`.
  fn from_sample(sample: &PlaquetteSample) -> Option<Self> {
    let finite = sample
      .matrix
      .iter()
      .flatten()
      .flatten()
      .chain(&[sample.trace])
      .all(|value| value.is_finite());
    let phases = sample
      .phases
      .iter()
      .all(|theta| theta.is_finite() && theta.abs() <= core::f64::consts::PI);
    (finite && phases).then(|| {
      Self(
        sample
          .matrix
          .map(|row| row.map(|[re, im]| Complex { re, im })),
      )
    })
  }

  fn entry(&self, row: usize, column: usize) -> Complex {
    self
      .0
      .get(row)
      .and_then(|cells| cells.get(column))
      .copied()
      .unwrap_or(Complex::ZERO)
  }

  fn mul(&self, other: &Self) -> Self {
    let mut out = [[Complex::ZERO; 3]; 3];
    for (row, cells) in out.iter_mut().enumerate() {
      for (column, cell) in cells.iter_mut().enumerate() {
        *cell = (0..3).fold(Complex::ZERO, |sum, k| {
          sum.add(self.entry(row, k).mul(other.entry(k, column)))
        });
      }
    }
    Self(out)
  }

  fn trace(&self) -> Complex {
    (0..3).fold(Complex::ZERO, |sum, k| sum.add(self.entry(k, k)))
  }

  fn determinant(&self) -> Complex {
    let e = |row, column| self.entry(row, column);
    let minor = |a: usize, b: usize| e(1, a).mul(e(2, b)).sub(e(1, b).mul(e(2, a)));
    e(0, 0)
      .mul(minor(1, 2))
      .sub(e(0, 1).mul(minor(0, 2)))
      .add(e(0, 2).mul(minor(0, 1)))
  }

  /// Whether this matrix is special unitary and agrees with the sample's eigenphases and trace.
  fn matches(&self, sample: &PlaquetteSample) -> bool {
    let [theta1, theta2] = sample.phases;
    let unitary = (0..3).all(|row| {
      (0..3).all(|column| {
        let dot = (0..3).fold(Complex::ZERO, |sum, k| {
          sum.add(self.entry(row, k).mul(self.entry(column, k).conj()))
        });
        dot.near(Self::IDENTITY.entry(row, column))
      })
    });
    let spectrum = Complex::phase(theta1)
      .add(Complex::phase(theta2))
      .add(Complex::phase(-(theta1 + theta2)));
    let cosines = (theta1.cos() + theta2.cos() + (theta1 + theta2).cos()) / 3.0;
    unitary
      && self.determinant().near(Complex::ONE)
      && self.trace().near(spectrum)
      && close(sample.trace, cosines)
  }
}

#[cfg(test)]
mod tests;
