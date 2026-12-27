//! Verifies perceptual `L2` contrast normalization and multi-scale wavelet detail boosting.

#![expect(
  clippy::indexing_slicing,
  clippy::missing_panics_doc,
  reason = "Test assertions inspect fixed-size RGBA pixel slices"
)]

use super::*;

#[test]
fn skips_empty_or_mismatched_buffers_and_transparent_or_flat_frames() {
  let mut scratch = FrameScratch::default();
  let mut empty = Vec::new();
  normalize_frame(&mut empty, 0, 1, &mut scratch);
  normalize_frame(&mut empty, 1, 0, &mut scratch);
  normalize_frame(&mut empty, usize::MAX, 2, &mut scratch);
  normalize_frame(&mut empty, usize::MAX / 2, 1, &mut scratch);
  let mut short = vec![10, 20, 30, 255];
  normalize_frame(&mut short, 2, 1, &mut scratch);
  assert_eq!(short, [10, 20, 30, 255]);

  let mut transparent = vec![0; 4 * 4 * 4];
  normalize_frame(&mut transparent, 4, 4, &mut scratch);
  assert!(transparent.iter().all(|&byte| byte == 0));

  let flat_orig = [80, 120, 160, 255].repeat(16);
  let mut flat = flat_orig.clone();
  normalize_frame(&mut flat, 4, 4, &mut scratch);
  assert_eq!(flat, flat_orig);
}

#[test]
fn lifts_dark_low_contrast_frames_and_boosts_edge_detail_without_touching_alpha() {
  let mut scratch = FrameScratch::default();
  // Dark gray gradient with contrast above the flat floor and mean below DARK_LIFT_THRESHOLD.
  let mut dark = Vec::with_capacity(8 * 8 * 4);
  for y in 0_u8..8 {
    for x in 0_u8..8 {
      let lum = if x < 4 { 20 + y * 4 } else { 55 + y * 4 };
      dark.extend_from_slice(&[lum, lum, lum, 255]);
    }
  }
  let before = dark.clone();
  normalize_frame(&mut dark, 8, 8, &mut scratch);
  assert_ne!(dark, before);
  assert!(dark.as_chunks::<4>().0.iter().all(|px| px[3] == 255));
  // Brighter side should have increased relative to before.
  assert!(dark[4 * 4] > before[4 * 4]);

  // High-contrast bright frame skips gamma lift and contrast scaling (gamma=1, gain=1),
  // exercising only the wavelet boost branch.
  let mut bright = Vec::with_capacity(8 * 8 * 4);
  for _y in 0_u8..8 {
    for x in 0_u8..8 {
      if x < 4 {
        bright.extend_from_slice(&[250, 220, 180, 255]);
      } else {
        bright.extend_from_slice(&[10, 10, 10, 255]);
      }
    }
  }
  let before_bright = bright.clone();
  normalize_frame(&mut bright, 8, 8, &mut scratch);
  assert_ne!(bright, before_bright);
  assert!(bright.as_chunks::<4>().0.iter().all(|px| px[3] == 255));

  // Mid-tone low-contrast frame (mu >= 0.28, sigma < TARGET_SIGMA) skips dark lift but scales contrast.
  let mut mid = Vec::with_capacity(8 * 8 * 4);
  for _y in 0_u8..8 {
    for x in 0_u8..8 {
      if x < 4 {
        mid.extend_from_slice(&[95, 95, 95, 255]);
      } else {
        mid.extend_from_slice(&[140, 140, 140, 255]);
      }
    }
  }
  let before_mid = mid.clone();
  normalize_frame(&mut mid, 8, 8, &mut scratch);
  assert_ne!(mid, before_mid);
  assert!(mid[4 * 4] > before_mid[4 * 4]);
}

#[test]
fn handles_saturated_highlights_and_transparent_surround() {
  let mut scratch = FrameScratch::default();
  // Mix of very dark pixels and highly saturated bright red so linear rescaling triggers max_ch > 1.0.
  let mut frame = vec![0_u8; 8 * 8 * 4];
  for y in 2..6 {
    for x in 2..6 {
      let idx = (y * 8 + x) * 4;
      if x < 4 {
        frame[idx..idx + 4].copy_from_slice(&[15, 2, 2, 255]);
      } else {
        frame[idx..idx + 4].copy_from_slice(&[255, 10, 10, 255]);
      }
    }
  }
  // Keep a small alpha pixel in the corner to check exact alpha preservation.
  frame[3] = 128;
  frame[0..3].copy_from_slice(&[100, 100, 100]);
  let orig_alphas: Vec<u8> = frame.as_chunks::<4>().0.iter().map(|px| px[3]).collect();
  normalize_frame(&mut frame, 8, 8, &mut scratch);
  let new_alphas: Vec<u8> = frame.as_chunks::<4>().0.iter().map(|px| px[3]).collect();
  assert_eq!(new_alphas, orig_alphas);
  // Very linear dark channel check (covers linear_to_srgb linear segment too).
  assert!(linear_to_srgb(0.001) < 0.02);
  assert!(srgb_to_linear(0.02) < 0.005);
}

#[test]
fn contrast_normalization_preserves_luma_order_in_shadows() {
  // Low-spread ramp around mid-tone mean so gamma = 1.0 and gain saturates at MAX_CONTRAST_GAIN.
  let mut frame = Vec::with_capacity(64 * 4);
  for lum in 5_u8..15 {
    frame.extend_from_slice(&[lum, lum, lum, 255]);
  }
  while frame.len() < 64 * 4 {
    let idx = frame.len() / 4;
    let lum = if idx % 2 == 0 { 112 } else { 156 };
    frame.extend_from_slice(&[lum, lum, lum, 255]);
  }
  apply_l2_contrast(&mut frame);
  let shadows: Vec<u8> = frame.as_chunks::<4>().0[..10]
    .iter()
    .map(|px| px[0])
    .collect();
  assert!(shadows.iter().all(|&lum| lum > 0));
  assert!(shadows.windows(2).all(|pair| pair[0] <= pair[1]));
}

#[test]
fn preserves_theorem_constant_bounds_and_handles_degenerate_and_tall_frames() {
  const { assert!((MAX_CONTRAST_GAIN - 1.0) * PI < 1.0) };
  const { assert!(DARK_LIFT_MIN_GAMMA > 0.0 && DARK_LIFT_MIN_GAMMA <= 1.0) };
  for kernel in [
    KERNEL_06.as_slice(),
    KERNEL_13.as_slice(),
    KERNEL_26.as_slice(),
  ] {
    let sum: f32 = kernel.iter().copied().sum();
    assert!((sum - 1.0).abs() < 1e-6, "kernel sum drifted: {sum}");
  }

  let mut scratch = FrameScratch::default();
  for pixel in [[0_u8, 0, 0, 255], [255, 255, 255, 255], [12, 34, 56, 200]] {
    let mut single = pixel.to_vec();
    normalize_frame(&mut single, 1, 1, &mut scratch);
    assert_eq!(single, pixel);
  }

  // Height 20 wraps past KERNEL_26's 17-row ring buffer.
  let mut tall = Vec::with_capacity(4 * 20 * 4);
  for y in 0_u8..20 {
    for x in 0_u8..4 {
      let lum: u8 = if (x + y) % 2 == 0 { 40 } else { 200 };
      tall.extend_from_slice(&[lum, lum.saturating_add(10), lum, 220]);
    }
  }
  let orig_alphas: Vec<u8> = tall.as_chunks::<4>().0.iter().map(|px| px[3]).collect();
  let before = tall.clone();
  normalize_frame(&mut tall, 4, 20, &mut scratch);
  assert_ne!(tall, before);
  let new_alphas: Vec<u8> = tall.as_chunks::<4>().0.iter().map(|px| px[3]).collect();
  assert_eq!(new_alphas, orig_alphas);
  assert!(scratch.ring.len() <= KERNEL_26.len() * 4);

  // Width 24 exercises both interior and edge-clamped slices of KERNEL_26 (radius 8).
  let mut wide = Vec::with_capacity(24 * 20 * 4);
  for y in 0_u8..20 {
    for x in 0_u8..24 {
      let lum: u8 = if (x + y) % 2 == 0 { 30 } else { 210 };
      wide.extend_from_slice(&[lum, lum.saturating_add(8), lum, 255]);
    }
  }
  let wide_before = wide.clone();
  normalize_frame(&mut wide, 24, 20, &mut scratch);
  assert_ne!(wide, wide_before);
  assert!(wide.as_chunks::<4>().0.iter().all(|px| px[3] == 255));
}

#[test]
fn srgb_lookup_tables_match_reference_within_one_lsb() {
  for channel in 0..=u8::MAX {
    let expected = srgb_to_linear(f32::from(channel) * INV_255);
    let actual = srgb_u8_to_linear(channel);
    assert!(
      (actual - expected).abs() < 1e-6,
      "LUT drift at channel {channel}: {actual} vs {expected}"
    );
  }
  let mut prev = 0_u8;
  for idx in 0..=LINEAR_LUT_MAX {
    let linear = lut_index_to_f32(idx) / lut_index_to_f32(LINEAR_LUT_MAX);
    let actual = linear_to_srgb_u8(linear);
    let expected = f32_to_u8(linear_to_srgb(linear));
    assert!(
      actual.abs_diff(expected) <= 1,
      "LUT drift at idx {idx}: {actual} vs {expected}"
    );
    assert!(actual >= prev, "LUT non-monotonic at idx {idx}");
    prev = actual;
  }
}
