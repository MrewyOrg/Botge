//! Verifies PNG and WebP metadata stripping and `Botge` provenance stamping.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  clippy::indexing_slicing,
  reason = "Test assertions inspect fixed fixture chunks"
)]

use anyhow::{Context as _, Result};
use base64::{Engine as _, engine::general_purpose::STANDARD};

use super::super::webp::tests::ANIMATED_OVERLAY;
use super::*;

fn png_chunk(tag: [u8; 4], data: &[u8]) -> Vec<u8> {
  let mut out = Vec::new();
  push_png_chunk(&mut out, tag, data);
  out
}

#[test]
fn strips_png_metadata_and_inserts_software_botge_before_iend() -> Result<()> {
  let pixel = crate::tests::png_pixel()?;
  let iend_at = pixel
    .windows(4)
    .rposition(|bytes| bytes == b"IEND")
    .and_then(|pos| pos.checked_sub(4))
    .context("fixture missing IEND")?;
  let mut dirty = pixel[..iend_at].to_vec();
  dirty.extend(png_chunk(*b"tEXt", b"Comment\0upstream"));
  dirty.extend(png_chunk(*b"eXIf", b"exifdata"));
  dirty.extend(png_chunk(*b"tIME", &[0x07, 0xea, 1, 1, 0, 0, 0]));
  dirty.extend(&pixel[iend_at..]);

  let cleaned = stamp_output(dirty, "emotes.png");
  let text = String::from_utf8_lossy(&cleaned);
  assert!(!text.contains("upstream"));
  assert!(!text.contains("exifdata"));
  assert!(
    cleaned
      .windows(PNG_SOFTWARE_TEXT.len())
      .any(|w| w == PNG_SOFTWARE_TEXT)
  );
  assert!(cleaned.ends_with(&pixel[iend_at..]));

  assert!(rewrite_png(b"not a png").is_none());
  assert!(rewrite_png(PNG_SIGNATURE).is_none());
  assert!(rewrite_png(&pixel[..pixel.len() - 4]).is_none());
  for truncated in [
    [PNG_SIGNATURE.as_slice(), b"\0\0"].concat(),
    [PNG_SIGNATURE.as_slice(), b"\0\0\0\0ab"].concat(),
    [PNG_SIGNATURE.as_slice(), b"\0\0\0\x05IHDR\0\0"].concat(),
    [PNG_SIGNATURE.as_slice(), b"\0\0\0\x01IHDR\0\0"].concat(),
  ] {
    assert!(rewrite_png(&truncated).is_none());
  }
  assert_eq!(stamp_output(b"raw".to_vec(), "emotes.gif"), b"raw");
  Ok(())
}

#[test]
#[expect(
  clippy::too_many_lines,
  reason = "Covers extended, simple VP8L/VP8, opaque, and malformed WebP containers in one test"
)]
fn strips_webp_metadata_and_stamps_xmp_for_extended_and_simple_containers() -> Result<()> {
  let base = STANDARD.decode(ANIMATED_OVERLAY)?;
  let mut dirty = Vec::from(b"RIFF\0\0\0\0WEBP".as_slice());
  for (tag, range) in webp_chunks(&base) {
    let payload = &base[range];
    if &tag == b"VP8X" {
      let mut vp8x = payload.to_vec();
      vp8x[0] |= VP8X_FLAG_EXIF | VP8X_FLAG_XMP;
      push_webp_chunk(&mut dirty, tag, &vp8x);
    } else {
      push_webp_chunk(&mut dirty, tag, payload);
    }
  }
  push_webp_chunk(&mut dirty, *b"EXIF", b"secret-exif");
  push_webp_chunk(&mut dirty, *b"XMP ", b"old-xmp");
  let riff_len = u32::try_from(dirty.len() - 8)?;
  dirty[4..8].copy_from_slice(&riff_len.to_le_bytes());

  let cleaned = stamp_output(dirty, "emotes.webp");
  let tags: Vec<[u8; 4]> = webp_chunks(&cleaned).map(|(tag, _)| tag).collect();
  assert!(!tags.contains(b"EXIF"));
  assert_eq!(tags.iter().filter(|t| *t == b"XMP ").count(), 1);
  let vp8x_range = webp_chunks(&cleaned)
    .find(|(tag, _)| tag == b"VP8X")
    .map(|(_, range)| range)
    .context("missing VP8X")?;
  assert_eq!(cleaned[vp8x_range.start] & VP8X_FLAG_EXIF, 0);
  assert_ne!(cleaned[vp8x_range.start] & VP8X_FLAG_XMP, 0);
  assert!(String::from_utf8_lossy(&cleaned).contains("xmp:CreatorTool=\"Botge\""));

  // Simple VP8L container (1x1 with alpha bit set) synthesizes VP8X.
  let lossless_bits: u32 = 1 << 28;
  let mut lossless_data = vec![0x2f];
  lossless_data.extend_from_slice(&lossless_bits.to_le_bytes());
  let mut simple_lossless = Vec::from(b"RIFF\0\0\0\0WEBP".as_slice());
  push_webp_chunk(&mut simple_lossless, *b"VP8L", &lossless_data);
  let len = u32::try_from(simple_lossless.len() - 8)?;
  simple_lossless[4..8].copy_from_slice(&len.to_le_bytes());
  let rewritten = rewrite_webp(&simple_lossless).context("vp8l rewrite failed")?;
  let first_tag = webp_chunks(&rewritten).next().map(|(t, _)| t);
  assert_eq!(first_tag, Some(*b"VP8X"));
  let vp8x_r = webp_chunks(&rewritten).next().context("missing vp8x")?.1;
  assert_eq!(
    rewritten[vp8x_r.start] & (VP8X_FLAG_XMP | VP8X_FLAG_ALPHA),
    VP8X_FLAG_XMP | VP8X_FLAG_ALPHA
  );

  // Simple VP8 + ALPH container synthesizes VP8X with alpha bit set.
  let mut simple_lossy = Vec::from(b"RIFF\0\0\0\0WEBP".as_slice());
  push_webp_chunk(&mut simple_lossy, *b"ALPH", &[0, 0]);
  let keyframe_header = [0_u8, 0, 0, 0x9d, 0x01, 0x2a, 8, 0, 4, 0];
  push_webp_chunk(&mut simple_lossy, *b"VP8 ", &keyframe_header);
  let len = u32::try_from(simple_lossy.len() - 8)?;
  simple_lossy[4..8].copy_from_slice(&len.to_le_bytes());
  let rewritten_lossy = rewrite_webp(&simple_lossy).context("vp8 rewrite failed")?;
  let header_range = webp_chunks(&rewritten_lossy)
    .next()
    .context("missing vp8x")?
    .1;
  assert_eq!(
    rewritten_lossy[header_range.start] & (VP8X_FLAG_XMP | VP8X_FLAG_ALPHA),
    VP8X_FLAG_XMP | VP8X_FLAG_ALPHA
  );

  // Opaque VP8 container without ALPH clears the alpha bit.
  let mut opaque_lossy = Vec::from(b"RIFF\0\0\0\0WEBP".as_slice());
  push_webp_chunk(&mut opaque_lossy, *b"VP8 ", &keyframe_header);
  let len = u32::try_from(opaque_lossy.len() - 8)?;
  opaque_lossy[4..8].copy_from_slice(&len.to_le_bytes());
  let rewritten_opaque = rewrite_webp(&opaque_lossy).context("opaque vp8 rewrite failed")?;
  let opaque_header = webp_chunks(&rewritten_opaque)
    .next()
    .context("missing vp8x")?
    .1;
  assert_eq!(
    rewritten_opaque[opaque_header.start] & (VP8X_FLAG_XMP | VP8X_FLAG_ALPHA),
    VP8X_FLAG_XMP
  );

  // Reject malformed containers.
  assert!(rewrite_webp(b"not webp").is_none());
  assert!(rewrite_webp(b"RIFF\x04\0\0\0XXXX").is_none());
  assert!(rewrite_webp(b"RIFF\x10\0\0\0WEBP").is_none());
  let mut short_lossless = Vec::from(b"RIFF\0\0\0\0WEBP".as_slice());
  push_webp_chunk(&mut short_lossless, *b"VP8L", &[0x2f, 0]);
  let bad_len = u32::try_from(short_lossless.len() - 8)?;
  short_lossless[4..8].copy_from_slice(&bad_len.to_le_bytes());
  assert!(rewrite_webp(&short_lossless).is_none());
  let mut short_header = Vec::from(b"RIFF\0\0\0\0WEBP".as_slice());
  push_webp_chunk(&mut short_header, *b"VP8X", &[0; 9]);
  let bad_len = u32::try_from(short_header.len() - 8)?;
  short_header[4..8].copy_from_slice(&bad_len.to_le_bytes());
  assert!(rewrite_webp(&short_header).is_none());
  let mut bad_lossless = Vec::from(b"RIFF\0\0\0\0WEBP".as_slice());
  push_webp_chunk(&mut bad_lossless, *b"VP8L", &[0x00, 0, 0, 0, 0]);
  let bad_len = u32::try_from(bad_lossless.len() - 8)?;
  bad_lossless[4..8].copy_from_slice(&bad_len.to_le_bytes());
  assert!(rewrite_webp(&bad_lossless).is_none());
  let mut bad_lossy = Vec::from(b"RIFF\0\0\0\0WEBP".as_slice());
  push_webp_chunk(&mut bad_lossy, *b"VP8 ", &[0; 10]);
  let bad_len = u32::try_from(bad_lossy.len() - 8)?;
  bad_lossy[4..8].copy_from_slice(&bad_len.to_le_bytes());
  assert!(rewrite_webp(&bad_lossy).is_none());
  let mut zero_width = Vec::from(b"RIFF\0\0\0\0WEBP".as_slice());
  push_webp_chunk(
    &mut zero_width,
    *b"VP8 ",
    &[0, 0, 0, 0x9d, 0x01, 0x2a, 0, 0, 4, 0],
  );
  let bad_len = u32::try_from(zero_width.len() - 8)?;
  zero_width[4..8].copy_from_slice(&bad_len.to_le_bytes());
  assert!(rewrite_webp(&zero_width).is_none());
  let mut no_codec = Vec::from(b"RIFF\0\0\0\0WEBP".as_slice());
  push_webp_chunk(&mut no_codec, *b"EXIF", b"xx");
  let bad_len = u32::try_from(no_codec.len() - 8)?;
  no_codec[4..8].copy_from_slice(&bad_len.to_le_bytes());
  assert!(rewrite_webp(&no_codec).is_none());
  Ok(())
}
