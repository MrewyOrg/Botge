//! `/gauge-emote confine`: a deterministic flux-tube card from the `D`-dimensional `SU(3)` tier.
//!
//! The tier's kernel-checked strong-coupling area law and correlator clustering formalize classical
//! Osterwalder–Seiler results.
//! Part III proves bounds, not distributions, and certifies only `β ≤ 1/400`, where links are
//! almost Haar-random. The card therefore samples nothing: it fades tiles by the certified
//! string-tension lower bound `σ_sc(D, β)` and quotes the clustering-rate lower bound `m_G(D, β)`
//! (`tab:su3d-evaluated`). Both are lower bounds, not the string tension or a glueball mass.

use core::fmt;

use botge_domain::emotes::Emote;

use crate::{OutOfRange, gauge::micro};

/// Lattice dimension `D` of a certified strong-coupling row.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Dimension {
  /// `2 + 1` dimensions.
  Three,
  /// `3 + 1` dimensions.
  #[default]
  Four,
}

impl Dimension {
  /// The dimension as an integer.
  #[must_use]
  pub const fn get(self) -> u8 {
    match self {
      Self::Three => 3,
      Self::Four => 4,
    }
  }
}

impl TryFrom<i64> for Dimension {
  type Error = OutOfRange;

  /// Accepts `3` or `4`.
  fn try_from(value: i64) -> Result<Self, OutOfRange> {
    match value {
      3 => Ok(Self::Three),
      4 => Ok(Self::Four),
      _ => Err(OutOfRange::new("dimension", 3, 4)),
    }
  }
}

/// One kernel-checked strong-coupling row `(D, β = 1/den)` with its `10⁻⁶` bounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StrongCoupling {
  dimension: Dimension,
  beta_den: u16,
  tension: (u32, u32),
  clustering: (u32, u32),
}

/// The strongest `D = 4` row, the default card.
const STRONGEST_FOUR: StrongCoupling = row(
  Dimension::Four,
  1000,
  (1_332_109, 1_332_110),
  (7_208_451, 7_208_452),
);

/// The six certified rows of `tab:su3d-evaluated`.
const ROWS: [StrongCoupling; 6] = [
  row(
    Dimension::Three,
    1000,
    (1_842_934, 1_842_935),
    (9_251_753, 9_251_754),
  ),
  row(
    Dimension::Three,
    500,
    (1_149_315, 1_149_316),
    (6_477_275, 6_477_276),
  ),
  row(
    Dimension::Three,
    250,
    (455_223, 455_224),
    (3_700_908, 3_700_909),
  ),
  STRONGEST_FOUR,
  row(
    Dimension::Four,
    500,
    (638_489, 638_490),
    (4_433_973, 4_433_974),
  ),
  row(
    Dimension::Four,
    400,
    (415_110, 415_111),
    (3_540_454, 3_540_455),
  ),
];

const fn row(
  dimension: Dimension,
  beta_den: u16,
  tension: (u32, u32),
  clustering: (u32, u32),
) -> StrongCoupling {
  StrongCoupling {
    dimension,
    beta_den,
    tension,
    clustering,
  }
}

impl StrongCoupling {
  /// Certified rows for `dimension`, strongest coupling first.
  pub fn choices(dimension: Dimension) -> impl Iterator<Item = Self> {
    ROWS
      .into_iter()
      .filter(move |row| row.dimension == dimension)
  }

  /// Finds the certified row for `dimension` whose `β` matches `raw` (`1/1000` or `0.001`).
  #[must_use]
  pub fn parse_option(dimension: Dimension, raw: &str) -> Option<Self> {
    let raw = raw.trim();
    Self::choices(dimension).find(|row| row.label() == raw || row.decimal() == raw)
  }

  /// The strongest certified coupling `β = 1/1000` for `dimension`.
  #[must_use]
  pub fn strongest(dimension: Dimension) -> Self {
    Self::choices(dimension).next().unwrap_or(STRONGEST_FOUR)
  }

  /// Lattice dimension of this row.
  #[must_use]
  pub const fn dimension(self) -> Dimension {
    self.dimension
  }

  /// Option label `1/den`.
  #[must_use]
  pub fn label(self) -> String {
    format!("1/{}", self.beta_den)
  }

  /// Decimal form of `β`.
  fn decimal(self) -> String {
    format!("{}", 1.0 / f64::from(self.beta_den))
  }

  /// Kernel-checked interval around the string-tension lower bound `σ_sc(D, β)`.
  #[must_use]
  pub fn tension(self) -> (f64, f64) {
    (micro(self.tension.0), micro(self.tension.1))
  }

  /// Kernel-checked interval around the clustering-rate lower bound `m_G(D, β)` of the
  /// inverse-Boltzmann plaquette correlator.
  #[must_use]
  pub fn clustering_rate(self) -> (f64, f64) {
    (micro(self.clustering.0), micro(self.clustering.1))
  }
}

/// Flux-tube length `R` in plaquettes (`1..=8`, default `4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Length(u8);

impl Length {
  /// Shortest tube.
  pub const MIN: u8 = 1;
  /// Longest tube; its `R + 2` tiles stay within one composition.
  pub const MAX: u8 = 8;

  /// The tube length `R`.
  #[must_use]
  pub const fn get(self) -> u8 {
    self.0
  }
}

impl Default for Length {
  fn default() -> Self {
    Self(4)
  }
}

impl TryFrom<i64> for Length {
  type Error = OutOfRange;

  /// Accepts `1..=8` without clamping.
  fn try_from(value: i64) -> Result<Self, OutOfRange> {
    u8::try_from(value)
      .ok()
      .filter(|length| (Self::MIN..=Self::MAX).contains(length))
      .map(Self)
      .ok_or_else(|| OutOfRange::new("length", Self::MIN.into(), Self::MAX.into()))
  }
}

/// Which endpoint emote a card cell shows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
  /// The `start` emote.
  Start,
  /// The `end` emote.
  End,
}

/// One drawn cell of the card: an endpoint emote at a certified opacity in `(0, 1]`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Cell {
  /// Emote shown in the cell.
  pub source: Source,
  /// Opacity from the certified bound.
  pub opacity: f64,
}

/// A certified flux tube between two emotes.
#[derive(Clone, Copy, Debug)]
pub struct FluxTube<'a> {
  start: &'a Emote,
  end: &'a Emote,
  coupling: StrongCoupling,
  length: Length,
}

impl<'a> FluxTube<'a> {
  /// Joins `start` and `end` by a tube of `length` plaquettes at a certified coupling.
  #[must_use]
  pub const fn new(
    start: &'a Emote,
    end: &'a Emote,
    coupling: StrongCoupling,
    length: Length,
  ) -> Self {
    Self {
      start,
      end,
      coupling,
      length,
    }
  }

  /// The two endpoint emotes, indexed by [`Source`] (`Start` first).
  #[must_use]
  pub const fn emotes(&self) -> [&'a Emote; 2] {
    [self.start, self.end]
  }

  /// Cells in the card's single row (`R + 2`).
  #[must_use]
  pub const fn columns(&self) -> usize {
    self.length.0 as usize + 2
  }

  /// Cells of the one-row card: `start`, `R` tube tiles, and `end`.
  ///
  /// Tube tile `d` shows `start` at the area factor `e^{-σ_sc d}` alone. This only illustrates the
  /// area law: the proved bound on a `d × 1` loop also carries the perimeter factor
  /// `e^{3D(d+1)}`, which exceeds one for every tile. The clustering bound `e · e^{-m_G d}` is at
  /// most `e^{1 - 3.54} < 0.08` at `d = 1` for every certified row, so it stays in the caption
  /// rather than drawing a row of invisible tiles.
  #[must_use]
  pub fn cells(&self) -> Vec<Cell> {
    let length = usize::from(self.length.0);
    let (tension, _) = self.coupling.tension();
    let tube = (1..=self.length.0).map(|d| Cell {
      source: Source::Start,
      opacity: (-tension * f64::from(d)).exp(),
    });
    let mut cells = Vec::with_capacity(length + 2);
    cells.push(Cell {
      source: Source::Start,
      opacity: 1.0,
    });
    cells.extend(tube);
    cells.push(Cell {
      source: Source::End,
      opacity: 1.0,
    });
    cells
  }
}

impl fmt::Display for FluxTube<'_> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let dimension = self.coupling.dimension.get();
    let (sigma_low, sigma_high) = self.coupling.tension();
    let (rate_low, rate_high) = self.coupling.clustering_rate();
    write!(
      f,
      "**Confining flux tube** · D = {dimension} · β = {} · R = {}\n\
       String-tension lower bound σ_sc ∈ ({sigma_low:.6}, {sigma_high:.6}): \
       |⟨W_R,T⟩| ≤ e^(3D(R+T)) · e^(−σ_sc R T)\n\
       Clustering-rate lower bound m_G ∈ ({rate_low:.6}, {rate_high:.6}): \
       connected plaquette correlator ≤ e · e^(−m_G d)\n\
       The tube fades by the area factor e^(−σ_sc d) alone, as an illustration. These are \
       Lean-checked classical (Osterwalder–Seiler) lattice bounds at strong coupling, not a \
       continuum Yang–Mills result.",
      self.coupling.label(),
      self.length.0,
    )
  }
}

#[cfg(test)]
mod tests;
