//! Unit tests for `botge_tui::media`.
#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  clippy::assertions_on_result_states,
  reason = "media tests construct synthetic PNG/GIF fixtures and assert decoding directly"
)]

use image::{
  Delay, Frame, ImageEncoder as _, Rgba, RgbaImage,
  codecs::{gif::GifEncoder, png::PngEncoder, webp::WebPEncoder},
};

use super::{
  DEFAULT_FRAME_DELAY_MS, MAX_DECODE_BYTES, decode_emote, fit_dimensions, scale_rgba_nearest,
  validate_dimensions,
};

fn make_png(w: u32, h: u32, color: [u8; 4]) -> Result<Vec<u8>, image::ImageError> {
  let img = RgbaImage::from_pixel(w, h, Rgba(color));
  let mut out = Vec::new();
  PngEncoder::new(&mut out).write_image(img.as_raw(), w, h, image::ExtendedColorType::Rgba8)?;
  Ok(out)
}

fn make_gif() -> Result<Vec<u8>, image::ImageError> {
  let mut out = Vec::new();
  let mut encoder = GifEncoder::new(&mut out);
  let f1 = Frame::from_parts(
    RgbaImage::from_pixel(4, 2, Rgba([255, 0, 0, 255])),
    0,
    0,
    Delay::from_numer_denom_ms(0, 1),
  );
  let f2 = Frame::from_parts(
    RgbaImage::from_pixel(4, 2, Rgba([0, 255, 0, 255])),
    0,
    0,
    Delay::from_numer_denom_ms(80, 1),
  );
  encoder.encode_frames([f1, f2])?;
  drop(encoder);
  Ok(out)
}

fn make_webp() -> Result<Vec<u8>, image::ImageError> {
  let img = RgbaImage::from_pixel(2, 2, Rgba([0, 0, 255, 255]));
  let mut out = Vec::new();
  WebPEncoder::new_lossless(&mut out).write_image(
    img.as_raw(),
    2,
    2,
    image::ExtendedColorType::Rgba8,
  )?;
  Ok(out)
}

#[test]
fn decodes_png_gif_and_webp_with_animation_toggle() -> Result<(), Box<dyn std::error::Error>> {
  let png = make_png(8, 4, [10, 20, 30, 255])?;
  let decoded_png = decode_emote(&png, true)?;
  assert_eq!((decoded_png.width, decoded_png.height), (8, 4));
  assert_eq!(decoded_png.delays_ms(), vec![DEFAULT_FRAME_DELAY_MS]);

  let scaled = decoded_png.scaled_to_fit(4, 4);
  assert_eq!((scaled.width, scaled.height), (4, 2));
  assert_eq!(decoded_png.scaled_to_fit(8, 4), decoded_png);

  let gif = make_gif()?;
  let anim_gif = decode_emote(&gif, true)?;
  assert_eq!(anim_gif.frames.len(), 2);
  assert_eq!(anim_gif.delays_ms(), vec![DEFAULT_FRAME_DELAY_MS, 80]);
  let static_gif = decode_emote(&gif, false)?;
  assert_eq!(static_gif.frames.len(), 1);

  let webp = make_webp()?;
  let decoded_webp = decode_emote(&webp, true)?;
  assert_eq!((decoded_webp.width, decoded_webp.height), (2, 2));
  let static_webp = decode_emote(&webp, false)?;
  assert_eq!(static_webp.frames.len(), 1);
  // Short RGBA source buffer exercises bounds-safe copy miss path.
  assert_eq!(scale_rgba_nearest(&[1, 2], 1, 1, 1, 1), vec![0, 0, 0, 0]);

  assert!(decode_emote(&[], true).is_err());
  assert!(decode_emote(&vec![0_u8; MAX_DECODE_BYTES + 1], true).is_err());
  assert!(decode_emote(b"not an image", true).is_err());

  // BMP magic bytes are recognized by guess_format but rejected by our allowlist.
  assert!(
    decode_emote(
      b"BM\x10\x00\x00\x00\x00\x00\x00\x00\x0e\x00\x00\x00\x00\x00",
      true
    )
    .is_err()
  );
  Ok(())
}

#[test]
fn validates_dimensions_and_scaling_math() {
  assert!(validate_dimensions(0, 10).is_err());
  assert!(validate_dimensions(10, 0).is_err());
  assert!(validate_dimensions(2048, 10).is_err());
  assert!(validate_dimensions(10, 2048).is_err());
  assert!(validate_dimensions(64, 64).is_ok());

  assert_eq!(fit_dimensions(0, 10, 20, 20), (1, 1));
  assert_eq!(fit_dimensions(10, 0, 20, 20), (1, 1));
  assert_eq!(fit_dimensions(10, 10, 0, 20), (1, 1));
  assert_eq!(fit_dimensions(10, 10, 20, 0), (1, 1));
  assert_eq!(fit_dimensions(100, 50, 20, 20), (20, 10));
  assert_eq!(fit_dimensions(50, 100, 20, 20), (10, 20));
  assert_eq!(scale_rgba_nearest(&[], 0, 2, 2, 2), Vec::<u8>::new());
  assert_eq!(scale_rgba_nearest(&[], 2, 0, 2, 2), Vec::<u8>::new());
  assert_eq!(scale_rgba_nearest(&[], 2, 2, 0, 2), Vec::<u8>::new());
  assert_eq!(scale_rgba_nearest(&[], 2, 2, 2, 0), Vec::<u8>::new());
  let px = vec![1, 2, 3, 4];
  assert_eq!(
    scale_rgba_nearest(&px, 1, 1, 2, 1),
    vec![1, 2, 3, 4, 1, 2, 3, 4]
  );
}
