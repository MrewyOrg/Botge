//! Per-emote perceptual `L2` contrast normalization and multi-scale wavelet detail boost.
//!
//! Runs directly on decoded RGBA frames in safe Rust with reusable [`FrameScratch`] buffers so
//! animated emotes process one frame at a time without extra allocations.

use std::{f32::consts::PI, sync::LazyLock};

/// Reciprocal of `255.0` used to normalize `u8` channels without per-pixel division.
const INV_255: f32 = 1.0 / 255.0;
/// Maximum index in the linear-to-sRGB lookup table (`4096` entries total).
const LINEAR_LUT_MAX: usize = 4095;
/// Length of the linear-to-sRGB lookup table.
const LINEAR_LUT_LEN: usize = LINEAR_LUT_MAX + 1;

/// Alpha-weighted perceptual sRGB luma threshold below which dark emotes get a gentle lift.
const DARK_LIFT_THRESHOLD: f32 = 0.28;
/// Slope converting darkness deficit (`DARK_LIFT_THRESHOLD - mu`) into gamma reduction.
const DARK_LIFT_SLOPE: f32 = 0.55;
/// Lower bound on dark-emote gamma lift to avoid washing out deep shadows.
const DARK_LIFT_MIN_GAMMA: f32 = 0.85;
/// Minimum perceptual luma spread required before `L2` contrast scaling activates.
const FLAT_SIGMA_FLOOR: f32 = 0.04;
/// Target alpha-weighted perceptual luma standard deviation for upward-only contrast scaling.
const TARGET_SIGMA: f32 = 0.28;
/// Upper bound on upward-only `L2` contrast gain.
const MAX_CONTRAST_GAIN: f32 = 1.31;
/// Minimum alpha sum or blurred alpha denominator before treating a pixel/frame as visible.
const ALPHA_EPSILON: f64 = 1e-5;
/// Small divisor floor protecting against division by zero in linear-light rescaling.
const LUM_EPSILON: f32 = 1e-5;

/// Fine difference-of-Gaussians detail boost weight (`sigma = 0.6` minus `sigma = 1.3`).
const WAVELET_FINE_EPS: f32 = 0.30;
/// Medium difference-of-Gaussians detail boost weight (`sigma = 1.3` minus `sigma = 2.6`).
const WAVELET_MEDIUM_EPS: f32 = 0.12;

/// Normalized 1D Gaussian kernel for `sigma = 0.6` (radius 2).
const KERNEL_06: [f32; 5] = [
  0.002_566_27,
  0.165_524_57,
  0.663_818_33,
  0.165_524_57,
  0.002_566_27,
];
/// Normalized 1D Gaussian kernel for `sigma = 1.3` (radius 4).
const KERNEL_13: [f32; 9] = [
  0.002_699_63,
  0.021_415_65,
  0.094_011_01,
  0.228_374_29,
  0.306_998_82,
  0.228_374_29,
  0.094_011_01,
  0.021_415_65,
  0.002_699_63,
];
/// Normalized 1D Gaussian kernel for `sigma = 2.6` (radius 8).
const KERNEL_26: [f32; 17] = [
  0.001_350_64,
  0.004_096_16,
  0.010_714_39,
  0.024_172_06,
  0.047_034_34,
  0.078_935_37,
  0.114_257_19,
  0.142_643_06,
  0.153_593_56,
  0.142_643_06,
  0.114_257_19,
  0.078_935_37,
  0.047_034_34,
  0.024_172_06,
  0.010_714_39,
  0.004_096_16,
  0.001_350_64,
];

/// Reusable float buffers shared across every frame of one emote normalization pass.
#[derive(Debug, Default)]
pub(super) struct FrameScratch {
  /// Premultiplied `[r*a, g*a, b*a, a]` buffer for a single source row.
  row_src: Vec<[f32; 4]>,
  /// Vertical blur accumulator for the current output row.
  row_acc: Vec<[f32; 4]>,
  /// Rolling ring buffer holding at most one kernel height of horizontally blurred rows.
  ring: Vec<[f32; 4]>,
  /// Accumulated RGB detail-boosted output before clamping to `u8`.
  accum: Vec<f32>,
}

/// Converts a small lookup-table index (`0..=4095`) exactly to `f32`.
#[expect(
  clippy::cast_precision_loss,
  reason = "LUT index 0..=4095 is exact in f32"
)]
const fn lut_index_to_f32(index: usize) -> f32 {
  index as f32
}

/// Precomputed sRGB-to-linear table for every `u8` channel value.
static SRGB_U8_TO_LINEAR: LazyLock<[f32; 256]> =
  LazyLock::new(|| std::array::from_fn(|idx| srgb_to_linear(lut_index_to_f32(idx) * INV_255)));

/// Precomputed linear-to-sRGB table quantized to `LINEAR_LUT_LEN` entries.
static LINEAR_TO_SRGB_U8: LazyLock<[u8; LINEAR_LUT_LEN]> = LazyLock::new(|| {
  std::array::from_fn(|idx| {
    f32_to_u8(linear_to_srgb(
      lut_index_to_f32(idx) / lut_index_to_f32(LINEAR_LUT_MAX),
    ))
  })
});

/// Looks up linear Rec.709 light for one `u8` sRGB channel.
#[expect(
  clippy::indexing_slicing,
  reason = "u8 index 0..=255 is always in bounds of the 256-entry LUT"
)]
fn srgb_u8_to_linear(channel: u8) -> f32 {
  SRGB_U8_TO_LINEAR[usize::from(channel)]
}

/// Looks up the quantized `u8` sRGB byte for one linear Rec.709 channel.
#[expect(
  clippy::cast_possible_truncation,
  clippy::cast_sign_loss,
  clippy::indexing_slicing,
  reason = "Value is clamped to 0.0..=1.0 and scaled to 0..=LINEAR_LUT_MAX before indexing"
)]
fn linear_to_srgb_u8(value: f32) -> u8 {
  let idx = (value.clamp(0.0, 1.0) * lut_index_to_f32(LINEAR_LUT_MAX)).round() as usize;
  LINEAR_TO_SRGB_U8[idx]
}

/// Converts one sRGB channel in `[0, 1]` to linear Rec.709 light.
fn srgb_to_linear(value: f32) -> f32 {
  if value <= 0.040_45 {
    value / 12.92
  } else {
    ((value + 0.055) / 1.055).max(0.0).powf(2.4)
  }
}

/// Converts one linear Rec.709 channel to sRGB in `[0, 1]`.
fn linear_to_srgb(value: f32) -> f32 {
  let clamped = value.clamp(0.0, 1.0);
  if clamped <= 0.003_130_8 {
    clamped * 12.92
  } else {
    1.055_f32.mul_add(clamped.powf(1.0 / 2.4), -0.055)
  }
}

/// Computes perceptual Rec.709 luma on normalized sRGB channels.
fn srgb_luma(red: f32, green: f32, blue: f32) -> f32 {
  0.2126_f32.mul_add(red, 0.7152_f32.mul_add(green, 0.0722 * blue))
}

/// Rounds a normalized channel in `[0, 1]` to a byte.
#[expect(
  clippy::cast_possible_truncation,
  clippy::cast_sign_loss,
  reason = "Value is clamped to 0.0..=255.0 before rounding"
)]
fn f32_to_u8(value: f32) -> u8 {
  (value.clamp(0.0, 1.0) * 255.0).round() as u8
}

/// Normalizes one RGBA frame with shadow-safe `L2` contrast and multi-scale wavelet boost.
///
/// Leaves alpha bytes untouched and returns immediately when dimensions are zero or do not match
/// `rgba.len()`.
pub(super) fn normalize_frame(
  rgba: &mut [u8],
  width: usize,
  height: usize,
  scratch: &mut FrameScratch,
) {
  let Some(pixels) = width.checked_mul(height).filter(|&count| count > 0) else {
    return;
  };
  let Some(expected_len) = pixels.checked_mul(4) else {
    return;
  };
  if rgba.len() != expected_len {
    return;
  }
  apply_l2_contrast(rgba);
  apply_wavelet_boost(rgba, width, height, pixels, scratch);
}

/// Applies alpha-weighted shadow-safe perceptual `L2` contrast normalization with gentle dark lift.
fn apply_l2_contrast(rgba: &mut [u8]) {
  let (pixels, _) = rgba.as_chunks::<4>();
  let (mut alpha_sum, mut lum_sum) = (0.0_f64, 0.0_f64);
  for &[r, g, b, a] in pixels {
    let alpha = f64::from(f32::from(a) * INV_255);
    let lum = f64::from(srgb_luma(
      f32::from(r) * INV_255,
      f32::from(g) * INV_255,
      f32::from(b) * INV_255,
    ));
    alpha_sum += alpha;
    lum_sum = alpha.mul_add(lum, lum_sum);
  }
  if alpha_sum <= ALPHA_EPSILON {
    return;
  }
  let mu = lum_sum / alpha_sum;
  let mut var_sum = 0.0_f64;
  for &[r, g, b, a] in pixels {
    let alpha = f64::from(f32::from(a) * INV_255);
    let diff = f64::from(srgb_luma(
      f32::from(r) * INV_255,
      f32::from(g) * INV_255,
      f32::from(b) * INV_255,
    )) - mu;
    var_sum = (alpha * diff).mul_add(diff, var_sum);
  }
  let sigma = (var_sum / alpha_sum).sqrt();
  if sigma < f64::from(FLAT_SIGMA_FLOOR) {
    return;
  }

  let mu_f32 = f64_to_f32(mu);
  let gamma = if mu_f32 < DARK_LIFT_THRESHOLD {
    DARK_LIFT_SLOPE
      .mul_add(-(DARK_LIFT_THRESHOLD - mu_f32), 1.0)
      .clamp(DARK_LIFT_MIN_GAMMA, 1.0)
  } else {
    1.0
  };
  let (mu1, sigma1) = if gamma < 1.0 {
    lifted_moments(rgba, gamma, alpha_sum)
  } else {
    (mu_f32, f64_to_f32(sigma))
  };
  let gain = (TARGET_SIGMA / sigma1).clamp(1.0, MAX_CONTRAST_GAIN);
  if gamma >= 1.0 && gain <= 1.0 {
    return;
  }

  let (pixels_mut, _) = rgba.as_chunks_mut::<4>();
  for [r, g, b, _] in pixels_mut {
    let (rf, gf, bf) = (
      f32::from(*r) * INV_255,
      f32::from(*g) * INV_255,
      f32::from(*b) * INV_255,
    );
    let lum = srgb_luma(rf, gf, bf);
    let lum1 = if gamma < 1.0 {
      lum.clamp(0.0, 1.0).powf(gamma)
    } else {
      lum
    };
    let window = (PI * lum1).sin().max(0.0);
    let y_new = ((gain - 1.0) * (lum1 - mu1))
      .mul_add(window, lum1)
      .clamp(0.0, 1.0);
    let scale = srgb_to_linear(y_new) / srgb_to_linear(lum).max(LUM_EPSILON);
    let mut rl = srgb_u8_to_linear(*r) * scale;
    let mut gl = srgb_u8_to_linear(*g) * scale;
    let mut bl = srgb_u8_to_linear(*b) * scale;
    let max_ch = rl.max(gl).max(bl);
    if max_ch > 1.0 {
      rl /= max_ch;
      gl /= max_ch;
      bl /= max_ch;
    }
    *r = linear_to_srgb_u8(rl);
    *g = linear_to_srgb_u8(gl);
    *b = linear_to_srgb_u8(bl);
  }
}

/// Narrowing helper for normalized luminance statistics in `[0, 1]`.
#[expect(
  clippy::cast_possible_truncation,
  reason = "Normalized luminance mean and standard deviation fit accurately in f32"
)]
const fn f64_to_f32(value: f64) -> f32 {
  value as f32
}

/// Computes alpha-weighted mean and standard deviation of `luma.powf(gamma)`.
fn lifted_moments(rgba: &[u8], gamma: f32, alpha_sum: f64) -> (f32, f32) {
  let (pixels, _) = rgba.as_chunks::<4>();
  let mut lum_sum = 0.0_f64;
  for &[r, g, b, a] in pixels {
    let alpha = f64::from(f32::from(a) * INV_255);
    let lum1 = f64::from(
      srgb_luma(
        f32::from(r) * INV_255,
        f32::from(g) * INV_255,
        f32::from(b) * INV_255,
      )
      .clamp(0.0, 1.0)
      .powf(gamma),
    );
    lum_sum = alpha.mul_add(lum1, lum_sum);
  }
  let mu1 = lum_sum / alpha_sum;
  let mut var_sum = 0.0_f64;
  for &[r, g, b, a] in pixels {
    let alpha = f64::from(f32::from(a) * INV_255);
    let diff = f64::from(
      srgb_luma(
        f32::from(r) * INV_255,
        f32::from(g) * INV_255,
        f32::from(b) * INV_255,
      )
      .clamp(0.0, 1.0)
      .powf(gamma),
    ) - mu1;
    var_sum = (alpha * diff).mul_add(diff, var_sum);
  }
  (f64_to_f32(mu1), f64_to_f32((var_sum / alpha_sum).sqrt()))
}

/// Applies alpha-normalized multi-scale wavelet detail boost in perceptual sRGB.
///
/// Accumulates `rgb + eps1 * B06 + (eps2 - eps1) * B13 - eps2 * B26`, which equals
/// `rgb + eps1 * (B06 - B13) + eps2 * (B13 - B26)` using a single RGB accumulator and a rolling
/// kernel-height ring buffer.
fn apply_wavelet_boost(
  rgba: &mut [u8],
  width: usize,
  height: usize,
  pixels: usize,
  scratch: &mut FrameScratch,
) {
  scratch.accum.resize(pixels.saturating_mul(3), 0.0);
  let (src_px, _) = rgba.as_chunks::<4>();
  let (accum_px, _) = scratch.accum.as_chunks_mut::<3>();
  for (&[r, g, b, _], accum) in src_px.iter().zip(accum_px.iter_mut()) {
    *accum = [
      f32::from(r) * INV_255,
      f32::from(g) * INV_255,
      f32::from(b) * INV_255,
    ];
  }

  let bands: [(&[f32], f32); 3] = [
    (&KERNEL_06, WAVELET_FINE_EPS),
    (&KERNEL_13, WAVELET_MEDIUM_EPS - WAVELET_FINE_EPS),
    (&KERNEL_26, -WAVELET_MEDIUM_EPS),
  ];
  let mut buffers = BlurBuffers {
    row_src: &mut scratch.row_src,
    row_acc: &mut scratch.row_acc,
    ring: &mut scratch.ring,
  };
  for band in bands {
    accumulate_blur(src_px, width, height, band, &mut buffers, accum_px);
  }

  let (dst_px, _) = rgba.as_chunks_mut::<4>();
  for ([r, g, b, _], &[ar, ag, ab]) in dst_px.iter_mut().zip(accum_px.iter()) {
    *r = f32_to_u8(ar);
    *g = f32_to_u8(ag);
    *b = f32_to_u8(ab);
  }
}

/// Mutable row buffers borrowed from [`FrameScratch`] alongside the pixel accumulator.
struct BlurBuffers<'a> {
  row_src: &'a mut Vec<[f32; 4]>,
  row_acc: &'a mut Vec<[f32; 4]>,
  ring: &'a mut Vec<[f32; 4]>,
}

/// Converts one RGBA row to premultiplied floats and applies edge-clamped 1D horizontal blur.
fn blur_horizontal_row(
  src_row: &[[u8; 4]],
  row_src: &mut [[f32; 4]],
  dst_row: &mut [[f32; 4]],
  kernel: &[f32],
) {
  let width = src_row.len();
  let radius = kernel.len() / 2;
  for (&[r, g, b, a], out) in src_row.iter().zip(row_src.iter_mut()) {
    let af = f32::from(a) * INV_255;
    *out = [
      f32::from(r) * INV_255 * af,
      f32::from(g) * INV_255 * af,
      f32::from(b) * INV_255 * af,
      af,
    ];
  }
  let first = row_src.first().copied().unwrap_or([0.0; 4]);
  let last = row_src.last().copied().unwrap_or([0.0; 4]);
  dst_row.fill([0.0; 4]);
  for (tap, &weight) in kernel.iter().enumerate() {
    if tap < radius {
      let shift = radius - tap;
      for out in dst_row.iter_mut().take(shift) {
        for (sum, val) in out.iter_mut().zip(first) {
          *sum = weight.mul_add(val, *sum);
        }
      }
      for (out, &px) in dst_row.iter_mut().skip(shift).zip(row_src.iter()) {
        for (sum, val) in out.iter_mut().zip(px) {
          *sum = weight.mul_add(val, *sum);
        }
      }
    } else {
      let shift = tap - radius;
      for (out, &px) in dst_row.iter_mut().zip(row_src.iter().skip(shift)) {
        for (sum, val) in out.iter_mut().zip(px) {
          *sum = weight.mul_add(val, *sum);
        }
      }
      for out in dst_row.iter_mut().skip(width.saturating_sub(shift)) {
        for (sum, val) in out.iter_mut().zip(last) {
          *sum = weight.mul_add(val, *sum);
        }
      }
    }
  }
}

/// Runs a streaming separable Gaussian blur and adds `weight * (blurred_rgb / blurred_alpha)`.
fn accumulate_blur(
  src_px: &[[u8; 4]],
  width: usize,
  height: usize,
  (kernel, weight): (&[f32], f32),
  buffers: &mut BlurBuffers<'_>,
  accum_px: &mut [[f32; 3]],
) {
  let klen = kernel.len();
  let radius = klen / 2;
  buffers.row_src.resize(width, [0.0; 4]);
  buffers.row_acc.resize(width, [0.0; 4]);
  buffers.ring.resize(klen.saturating_mul(width), [0.0; 4]);

  for (src_row, dst_row) in src_px
    .chunks_exact(width)
    .take(radius.min(height - 1) + 1)
    .zip(buffers.ring.chunks_exact_mut(width))
  {
    blur_horizontal_row(src_row, buffers.row_src, dst_row, kernel);
  }

  for (y, accum_row) in accum_px.chunks_exact_mut(width).enumerate() {
    let next = y + radius;
    if y > 0 && next < height {
      for (src_row, dst_row) in src_px.chunks_exact(width).skip(next).take(1).zip(
        buffers
          .ring
          .chunks_exact_mut(width)
          .skip(next % klen)
          .take(1),
      ) {
        blur_horizontal_row(src_row, buffers.row_src, dst_row, kernel);
      }
    }
    buffers.row_acc.fill([0.0; 4]);
    for (tap, &kweight) in kernel.iter().enumerate() {
      let sy = (y + tap).saturating_sub(radius).min(height - 1);
      let slot = sy % klen;
      for ring_row in buffers.ring.chunks_exact(width).skip(slot).take(1) {
        for (acc, &px) in buffers.row_acc.iter_mut().zip(ring_row) {
          for (sum, val) in acc.iter_mut().zip(px) {
            *sum = kweight.mul_add(val, *sum);
          }
        }
      }
    }
    for ([ar, ag, ab], &[br, bg, bb, ba]) in accum_row.iter_mut().zip(buffers.row_acc.iter()) {
      if f64::from(ba) <= ALPHA_EPSILON {
        continue;
      }
      let inv_a = weight / ba;
      *ar = br.mul_add(inv_a, *ar);
      *ag = bg.mul_add(inv_a, *ag);
      *ab = bb.mul_add(inv_a, *ab);
    }
  }
}

#[cfg(test)]
mod tests;
