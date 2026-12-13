//! Typed render-plan structures mirroring the Lean 4 `BotgeLangLean` JSON schema.

use serde::{Deserialize, Serialize};

/// Canonical dihedral (`D4`) spatial symmetry for one emote.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Dihedral {
  /// Counter-clockwise quarter-turn rotation count (`0..=3`, corresponding to 0/90/180/270 deg).
  pub rot: u8,
  /// Whether horizontal reflection precedes rotation.
  pub flip: bool,
}

impl Dihedral {
  /// Returns `true` when this transform is the identity symmetry.
  #[must_use]
  pub const fn is_identity(self) -> bool {
    self.rot == 0 && !self.flip
  }
}

/// Canonical temporal transform emitted by `BotgeLangLean`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum TemporalTransform {
  /// Absorbing static frame sample at normalized position `num / den` in `[0, 1]`.
  Frozen {
    /// Sample numerator (`0 <= num <= den`).
    num: u32,
    /// Sample denominator (`den > 0`).
    den: u32,
  },
  /// Bounded animated playback.
  Playing {
    /// Rational speed multiplier numerator.
    speed_num: u32,
    /// Rational speed multiplier denominator.
    speed_den: u32,
    /// Whether playback frames are reversed.
    reversed: bool,
    /// Number of playback cycles (`1..=8`).
    loops: u8,
  },
}

impl Default for TemporalTransform {
  fn default() -> Self {
    Self::Playing {
      speed_num: 1,
      speed_den: 1,
      reversed: false,
      loops: 1,
    }
  }
}

impl TemporalTransform {
  /// Returns `true` when this transform is identity playback (`1x` forward, 1 loop).
  #[must_use]
  pub const fn is_identity(self) -> bool {
    matches!(
      self,
      Self::Playing {
        speed_num,
        speed_den,
        reversed: false,
        loops: 1,
      } if speed_num == speed_den
    )
  }

  /// Computes single-cycle duration in milliseconds before repeating `loops` times.
  ///
  /// Returns `None` for static inputs, `Frozen` transforms, or zero speed.
  #[must_use]
  pub fn single_cycle_duration_ms(self, raw_ms: Option<u64>) -> Option<u64> {
    let ms = raw_ms?;
    match self {
      Self::Frozen { .. } => None,
      Self::Playing {
        speed_num,
        speed_den,
        ..
      } => {
        let sn = u64::from(speed_num);
        if sn == 0 {
          return None;
        }
        let sd = u64::from(speed_den);
        Some(ms.saturating_mul(sd).saturating_add(sn - 1) / sn)
      }
    }
  }

  /// Computes effective playback duration in milliseconds matching `BotgeLangLean.Temporal`.
  ///
  /// Returns `None` for static inputs or `Frozen` transforms.
  #[must_use]
  pub fn effective_duration_ms(self, raw_ms: Option<u64>) -> Option<u64> {
    match self {
      Self::Frozen { .. } => None,
      Self::Playing { loops, .. } => self
        .single_cycle_duration_ms(raw_ms)
        .map(|scaled| scaled.saturating_mul(u64::from(loops))),
    }
  }
}

/// 24-bit sRGB color value for `tint`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Rgb {
  /// Red channel (`0..=255`).
  pub r: u8,
  /// Green channel (`0..=255`).
  pub g: u8,
  /// Blue channel (`0..=255`).
  pub b: u8,
}

/// Canonical color and alpha transform emitted by `BotgeLangLean`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ColorTransform {
  /// Whether RGB channels are inverted.
  pub invert: bool,
  /// Whether saturation is collapsed to grayscale.
  pub grayscale: bool,
  /// Hue shift in degrees (`0..=359`).
  pub hue_deg: u16,
  /// Optional RGB tint color.
  pub tint: Option<Rgb>,
  /// Opacity multiplier in basis points (`0..=10000`).
  pub opacity_bps: u16,
}

impl ColorTransform {
  /// Returns `true` when every color channel adjustment is an identity.
  #[must_use]
  pub const fn is_identity(self) -> bool {
    !self.invert
      && !self.grayscale
      && self.hue_deg == 0
      && self.tint.is_none()
      && self.opacity_bps == 10_000
  }
}

impl Default for ColorTransform {
  fn default() -> Self {
    Self {
      invert: false,
      grayscale: false,
      hue_deg: 0,
      tint: None,
      opacity_bps: 10_000,
    }
  }
}

/// Combined orthogonal (`D4` spatial, temporal, and color) transform.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CanonicalTransform {
  /// Spatial dihedral transform.
  pub dihedral: Dihedral,
  /// Temporal transform.
  pub temporal: TemporalTransform,
  /// Color transform.
  pub color: ColorTransform,
}

impl CanonicalTransform {
  /// Returns `true` when spatial, temporal, and color transforms are all identities.
  #[must_use]
  pub const fn is_identity(self) -> bool {
    self.dihedral.is_identity() && self.temporal.is_identity() && self.color.is_identity()
  }
}

/// One resolved input emote and its canonical fused transform.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompiledItem {
  /// Emote token as written in source.
  pub token: String,
  /// Whether the guild catalog marks this emote as an overlay.
  pub overlay: bool,
  /// Canonical fused transform.
  pub transform: CanonicalTransform,
}

/// Verified flat render plan emitted by the Lean compiler binary.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RenderPlan {
  /// Ordered compiled items (`1..=32`).
  pub items: Vec<CompiledItem>,
  /// Items partitioned into overlay columns.
  pub columns: Vec<Vec<CompiledItem>>,
}

/// Structured user-facing compiler diagnostic from Lean.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Diagnostic {
  /// Stable machine-readable error code.
  pub code: String,
  /// User-safe error explanation.
  pub message: String,
}

/// JSON request payload sent to `botge_lang --compile` on stdin.
#[derive(Debug, Serialize)]
pub(crate) struct CompileRequest<'a> {
  pub(crate) source: &'a str,
  pub(crate) overlays: &'a [String],
}

/// JSON response payload read from `botge_lang --compile` stdout.
#[derive(Debug, Deserialize)]
pub(crate) struct RawCompileResponse {
  pub(crate) ok: bool,
  pub(crate) plan: Option<RenderPlan>,
  pub(crate) error: Option<Diagnostic>,
}
