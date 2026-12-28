//! Bounded PNG, GIF, and WebP emote decoding and scaling for terminal previews.

use std::io::Cursor;

use image::{
  AnimationDecoder as _, ImageFormat, RgbaImage,
  codecs::{gif::GifDecoder, webp::WebPDecoder},
};

/// Maximum raw encoded emote payload decoded in memory (8 MiB).
pub const MAX_DECODE_BYTES: usize = 8 * 1024 * 1024;
/// Maximum width or height accepted from a decoded emote image.
pub const MAX_IMAGE_DIM: u32 = 1024;
/// Maximum number of frames retained for an animated emote.
pub const MAX_ANIMATION_FRAMES: usize = 120;
/// Default delay applied when an encoded animation frame reports 0 ms.
pub const DEFAULT_FRAME_DELAY_MS: u32 = 100;

/// Single decoded RGBA8 animation frame.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EmoteFrame {
  /// Tightly packed RGBA8 pixel buffer (`width * height * 4` bytes).
  pub rgba: Vec<u8>,
  /// Frame display duration in milliseconds (always >= 10 ms).
  pub delay_ms: u32,
}

/// Decoded static or animated emote image.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DecodedEmote {
  /// Decoded frames (always non-empty).
  pub frames: Vec<EmoteFrame>,
  /// Image width in pixels.
  pub width: u32,
  /// Image height in pixels.
  pub height: u32,
}

impl DecodedEmote {
  /// Returns frame durations in milliseconds.
  #[must_use]
  pub fn delays_ms(&self) -> Vec<u32> {
    self.frames.iter().map(|frame| frame.delay_ms).collect()
  }

  /// Scales every frame to fit within `(max_width, max_height)` while preserving aspect ratio.
  #[must_use]
  pub fn scaled_to_fit(&self, max_width: u32, max_height: u32) -> Self {
    let (target_w, target_h) = fit_dimensions(self.width, self.height, max_width, max_height);
    if target_w == self.width && target_h == self.height {
      return self.clone();
    }
    let frames = self
      .frames
      .iter()
      .map(|frame| EmoteFrame {
        rgba: scale_rgba_nearest(&frame.rgba, self.width, self.height, target_w, target_h),
        delay_ms: frame.delay_ms,
      })
      .collect();
    Self {
      frames,
      width: target_w,
      height: target_h,
    }
  }
}

/// Formats a decoding error into a user-safe message string.
fn decode_err(err: impl std::fmt::Display) -> String {
  format!("Failed to decode emote image: {err}")
}

/// Decodes PNG, GIF, or WebP bytes into bounded RGBA8 frames.
///
/// When `animate` is `false`, only the first frame is returned.
///
/// # Errors
///
/// Returns an error if the payload exceeds size limits, has an unsupported format, exceeds
/// dimension limits, or fails to decode.
pub fn decode_emote(bytes: &[u8], animate: bool) -> Result<DecodedEmote, String> {
  if bytes.is_empty() || bytes.len() > MAX_DECODE_BYTES {
    return Err("Emote media payload is empty or exceeds size limit.".to_owned());
  }
  let format = image::guess_format(bytes).map_err(decode_err)?;
  match format {
    ImageFormat::Gif if animate => decode_gif_frames(bytes),
    ImageFormat::WebP if animate => decode_webp_frames(bytes),
    ImageFormat::Png | ImageFormat::Gif | ImageFormat::WebP => decode_static_frame(bytes, format),
    _ => Err("Unsupported emote image format.".to_owned()),
  }
}

/// Decodes only the first frame of a PNG, GIF, or WebP image.
///
/// # Errors
///
/// Returns an error if decoding fails or image dimensions exceed [`MAX_IMAGE_DIM`].
fn decode_static_frame(bytes: &[u8], format: ImageFormat) -> Result<DecodedEmote, String> {
  let image = image::load_from_memory_with_format(bytes, format).map_err(decode_err)?;
  let rgba = image.to_rgba8();
  validate_dimensions(rgba.width(), rgba.height())?;
  let (width, height) = (rgba.width(), rgba.height());
  Ok(DecodedEmote {
    frames: vec![EmoteFrame {
      rgba: rgba.into_raw(),
      delay_ms: DEFAULT_FRAME_DELAY_MS,
    }],
    width,
    height,
  })
}

/// Decodes animated GIF frames using `GifDecoder`.
///
/// # Errors
///
/// Returns an error if decoding fails, dimensions exceed limits, or the GIF has no frames.
fn decode_gif_frames(bytes: &[u8]) -> Result<DecodedEmote, String> {
  let decoder = GifDecoder::new(Cursor::new(bytes)).map_err(decode_err)?;
  collect_animation_frames(decoder.into_frames())
}

/// Decodes animated or static WebP frames using `WebPDecoder`.
///
/// # Errors
///
/// Returns an error if decoding fails or dimensions exceed limits.
fn decode_webp_frames(bytes: &[u8]) -> Result<DecodedEmote, String> {
  let decoder = WebPDecoder::new(Cursor::new(bytes)).map_err(decode_err)?;
  if !decoder.has_animation() {
    return decode_static_frame(bytes, ImageFormat::WebP);
  }
  collect_animation_frames(decoder.into_frames())
}

/// Collects up to [`MAX_ANIMATION_FRAMES`] validated RGBA8 frames from an `image::Frames` stream.
///
/// # Errors
///
/// Returns an error if a frame fails to decode, dimensions exceed limits, or zero frames exist.
fn collect_animation_frames(frames: image::Frames<'_>) -> Result<DecodedEmote, String> {
  let mut decoded = Vec::new();
  let mut width = 0_u32;
  let mut height = 0_u32;
  for item in frames.take(MAX_ANIMATION_FRAMES) {
    let frame = item.map_err(decode_err)?;
    let (numer, denom) = frame.delay().numer_denom_ms();
    let raw_delay = numer.checked_div(denom).unwrap_or(DEFAULT_FRAME_DELAY_MS);
    let delay_ms = if raw_delay == 0 {
      DEFAULT_FRAME_DELAY_MS
    } else {
      raw_delay.max(10)
    };
    let buffer: RgbaImage = frame.into_buffer();
    if decoded.is_empty() {
      width = buffer.width();
      height = buffer.height();
      validate_dimensions(width, height)?;
    }
    decoded.push(EmoteFrame {
      rgba: buffer.into_raw(),
      delay_ms,
    });
  }
  if decoded.is_empty() {
    return Err("Emote animation contained no frames.".to_owned());
  }
  Ok(DecodedEmote {
    frames: decoded,
    width,
    height,
  })
}

/// Validates non-zero bounded dimensions.
///
/// # Errors
///
/// Returns an error if width or height is zero or exceeds [`MAX_IMAGE_DIM`].
fn validate_dimensions(width: u32, height: u32) -> Result<(), String> {
  if width == 0 || height == 0 {
    return Err("Emote image has empty dimensions.".to_owned());
  }
  if width > MAX_IMAGE_DIM || height > MAX_IMAGE_DIM {
    return Err(format!(
      "Emote image dimensions ({width}x{height}) exceed {MAX_IMAGE_DIM}px limit."
    ));
  }
  Ok(())
}

/// Computes aspect-ratio-preserving pixel dimensions fitting within `(max_w, max_h)`.
#[must_use]
pub fn fit_dimensions(src_w: u32, src_h: u32, max_w: u32, max_h: u32) -> (u32, u32) {
  if src_w == 0 || src_h == 0 || max_w == 0 || max_h == 0 {
    return (1, 1);
  }
  let orig_width = u64::from(src_w);
  let orig_height = u64::from(src_h);
  let limit_width = u64::from(max_w);
  let limit_height = u64::from(max_h);
  // Compare width / height ratios via cross-multiplication to avoid floating-point math.
  let (out_width, out_height) =
    if orig_width.saturating_mul(limit_height) >= orig_height.saturating_mul(limit_width) {
      let scaled_height = orig_height
        .saturating_mul(limit_width)
        .saturating_add(orig_width / 2)
        / orig_width;
      (limit_width, scaled_height.clamp(1, limit_height))
    } else {
      let scaled_width = orig_width
        .saturating_mul(limit_height)
        .saturating_add(orig_height / 2)
        / orig_height;
      (scaled_width.clamp(1, limit_width), limit_height)
    };
  let width = u32::try_from(out_width).unwrap_or(1);
  let height = u32::try_from(out_height).unwrap_or(1);
  (width, height)
}

/// Resizes an RGBA8 pixel buffer using safe integer nearest-neighbor sampling.
#[must_use]
pub fn scale_rgba_nearest(src: &[u8], src_w: u32, src_h: u32, dst_w: u32, dst_h: u32) -> Vec<u8> {
  let out_w = usize::try_from(dst_w).unwrap_or(0);
  let out_h = usize::try_from(dst_h).unwrap_or(0);
  let in_w = usize::try_from(src_w).unwrap_or(0);
  let in_h = usize::try_from(src_h).unwrap_or(0);
  if out_w == 0 || out_h == 0 || in_w == 0 || in_h == 0 {
    return Vec::new();
  }
  let mut dst = vec![0_u8; out_w.saturating_mul(out_h).saturating_mul(4)];
  for y in 0..out_h {
    let sy = y.saturating_mul(in_h) / out_h;
    for x in 0..out_w {
      let sx = x.saturating_mul(in_w) / out_w;
      let src_idx = sy.saturating_mul(in_w).saturating_add(sx).saturating_mul(4);
      let dst_idx = y.saturating_mul(out_w).saturating_add(x).saturating_mul(4);
      if let (Some(src_px), Some(dst_px)) = (
        src.get(src_idx..src_idx + 4),
        dst.get_mut(dst_idx..dst_idx + 4),
      ) {
        dst_px.copy_from_slice(src_px);
      }
    }
  }
  dst
}

#[cfg(test)]
mod tests;
