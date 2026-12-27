//! Strips upstream metadata chunks and stamps `Botge` provenance on PNG and WebP outputs.

use super::webp::webp_chunks;

/// Standard PNG file signature.
const PNG_SIGNATURE: &[u8; 8] = b"\x89PNG\r\n\x1a\n";
/// Payload written inside the output PNG `tEXt` chunk (`keyword\0value`).
const PNG_SOFTWARE_TEXT: &[u8] = b"Software\0Botge";
/// Minimal XMP metadata packet stamped into rendered WebP attachments.
const WEBP_XMP_PACKET: &[u8] = concat!(
  "<x:xmpmeta xmlns:x=\"adobe:ns:meta/\">",
  "<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\">",
  "<rdf:Description xmlns:xmp=\"http://ns.adobe.com/xap/1.0/\" xmp:CreatorTool=\"Botge\"/>",
  "</rdf:RDF></x:xmpmeta>",
)
.as_bytes();
/// WebP `VP8X` flag bit indicating an `XMP ` chunk is present.
const VP8X_FLAG_XMP: u8 = 0x04;
/// WebP `VP8X` flag bit indicating an `EXIF` chunk is present.
const VP8X_FLAG_EXIF: u8 = 0x08;
/// WebP `VP8X` flag bit indicating an alpha plane is present.
const VP8X_FLAG_ALPHA: u8 = 0x10;
/// Bitmask for a 14-bit WebP canvas dimension field.
const WEBP_DIM_MASK: u32 = 0x3fff;

/// Computes the IEEE 802.3 CRC-32 checksum across concatenated byte slices.
fn crc32(slices: &[&[u8]]) -> u32 {
  let mut crc = 0xffff_ffff_u32;
  for slice in slices {
    for &byte in *slice {
      crc ^= u32::from(byte);
      for _ in 0..8 {
        let mask = 0u32.wrapping_sub(crc & 1);
        crc = (crc >> 1) ^ (0xedb8_8320 & mask);
      }
    }
  }
  !crc
}

/// Appends one length-prefixed, CRC-protected PNG chunk.
#[expect(
  clippy::cast_possible_truncation,
  reason = "Botge media attachments are bounded to 20 MiB"
)]
fn push_png_chunk(out: &mut Vec<u8>, chunk_type: [u8; 4], data: &[u8]) {
  out.extend_from_slice(&(data.len() as u32).to_be_bytes());
  out.extend_from_slice(&chunk_type);
  out.extend_from_slice(data);
  out.extend_from_slice(&crc32(&[&chunk_type, data]).to_be_bytes());
}

/// Strips metadata chunks from a PNG and inserts `Software=Botge` before `IEND`.
///
/// Returns `None` when the input is not a well-formed PNG terminated by `IEND`.
pub(super) fn rewrite_png(bytes: &[u8]) -> Option<Vec<u8>> {
  let mut rest = bytes.strip_prefix(PNG_SIGNATURE)?;
  let mut out = Vec::with_capacity(bytes.len().saturating_add(32));
  out.extend_from_slice(PNG_SIGNATURE);
  let mut saw_iend = false;

  while !rest.is_empty() {
    let (len_bytes, after_len) = rest.split_first_chunk::<4>()?;
    let (tag, after_tag) = after_len.split_first_chunk::<4>()?;
    let length = usize::try_from(u32::from_be_bytes(*len_bytes)).ok()?;
    let (data, after_data) = after_tag.split_at_checked(length)?;
    let (crc_bytes, tail) = after_data.split_first_chunk::<4>()?;
    rest = tail;

    if matches!(tag, b"tEXt" | b"iTXt" | b"zTXt" | b"eXIf" | b"tIME") {
      continue;
    }
    if tag == b"IEND" {
      push_png_chunk(&mut out, *b"tEXt", PNG_SOFTWARE_TEXT);
      saw_iend = true;
    }
    out.extend_from_slice(len_bytes);
    out.extend_from_slice(tag);
    out.extend_from_slice(data);
    out.extend_from_slice(crc_bytes);
    if saw_iend {
      break;
    }
  }
  saw_iend.then_some(out)
}

/// Appends one RIFF chunk with an even-length padding byte when needed.
#[expect(
  clippy::cast_possible_truncation,
  reason = "Botge media attachments are bounded to 20 MiB"
)]
fn push_webp_chunk(out: &mut Vec<u8>, tag: [u8; 4], data: &[u8]) {
  out.extend_from_slice(&tag);
  out.extend_from_slice(&(data.len() as u32).to_le_bytes());
  out.extend_from_slice(data);
  if data.len() % 2 == 1 {
    out.push(0);
  }
}

/// Reads canvas dimensions and alpha presence from a simple `VP8L` or `VP8 ` bitstream.
fn simple_webp_info(bytes: &[u8]) -> Option<(u32, u32, bool)> {
  let mut has_alpha = false;
  let mut dims = None;
  for (tag, range) in webp_chunks(bytes) {
    let payload = bytes.get(range)?;
    if &tag == b"ALPH" {
      has_alpha = true;
    } else if &tag == b"VP8L" {
      let &[sig, b0, b1, b2, b3, ..] = payload else {
        return None;
      };
      if sig != 0x2f {
        return None;
      }
      let bits = u32::from_le_bytes([b0, b1, b2, b3]);
      let width = (bits & WEBP_DIM_MASK) + 1;
      let height = ((bits >> 14) & WEBP_DIM_MASK) + 1;
      let alpha = (bits >> 28) & 1 == 1;
      dims = Some((width, height, alpha));
    } else if &tag == b"VP8 " {
      let &[0x9d, 0x01, 0x2a, w0, w1, h0, h1] = payload.get(3..10)? else {
        return None;
      };
      let width = u32::from(u16::from_le_bytes([w0, w1])) & WEBP_DIM_MASK;
      let height = u32::from(u16::from_le_bytes([h0, h1])) & WEBP_DIM_MASK;
      dims = Some((width, height, false));
    }
  }
  let (width, height, alpha) = dims?;
  (width > 0 && height > 0).then_some((width, height, alpha || has_alpha))
}

/// Encodes a 10-byte `VP8X` extended WebP header payload.
const fn vp8x_payload(width: u32, height: u32, has_alpha: bool) -> [u8; 10] {
  let flags = VP8X_FLAG_XMP | if has_alpha { VP8X_FLAG_ALPHA } else { 0 };
  let [w0, w1, w2, _] = width.saturating_sub(1).to_le_bytes();
  let [h0, h1, h2, _] = height.saturating_sub(1).to_le_bytes();
  [flags, 0, 0, 0, w0, w1, w2, h0, h1, h2]
}

/// Strips `EXIF` and `XMP ` chunks from a WebP container and appends a `Botge` `XMP ` chunk.
///
/// Synthesizes a `VP8X` header for simple static `VP8 ` or `VP8L` containers. Returns `None`
/// when the RIFF header or codec header cannot be parsed cleanly.
pub(super) fn rewrite_webp(bytes: &[u8]) -> Option<Vec<u8>> {
  let &[
    b'R',
    b'I',
    b'F',
    b'F',
    s0,
    s1,
    s2,
    s3,
    b'W',
    b'E',
    b'B',
    b'P',
    ..,
  ] = bytes
  else {
    return None;
  };
  let declared = usize::try_from(u32::from_le_bytes([s0, s1, s2, s3]))
    .ok()?
    .checked_add(8)?;
  if declared != bytes.len() {
    return None;
  }

  let has_vp8x = webp_chunks(bytes).any(|(tag, _)| &tag == b"VP8X");
  let mut out = Vec::with_capacity(bytes.len().saturating_add(WEBP_XMP_PACKET.len() + 32));
  out.extend_from_slice(b"RIFF\0\0\0\0WEBP");

  if !has_vp8x {
    let (width, height, has_alpha) = simple_webp_info(bytes)?;
    push_webp_chunk(&mut out, *b"VP8X", &vp8x_payload(width, height, has_alpha));
  }

  for (tag, range) in webp_chunks(bytes) {
    if matches!(&tag, b"EXIF" | b"XMP ") {
      continue;
    }
    let payload = bytes.get(range)?;
    if &tag == b"VP8X" {
      if payload.len() != 10 {
        return None;
      }
      let mut updated = [0_u8; 10];
      updated.copy_from_slice(payload);
      let [flags, ..] = &mut updated;
      *flags = (*flags & !VP8X_FLAG_EXIF) | VP8X_FLAG_XMP;
      push_webp_chunk(&mut out, tag, &updated);
    } else {
      push_webp_chunk(&mut out, tag, payload);
    }
  }

  push_webp_chunk(&mut out, *b"XMP ", WEBP_XMP_PACKET);
  let riff_len = u32::try_from(out.len().checked_sub(8)?).ok()?;
  out.get_mut(4..8)?.copy_from_slice(&riff_len.to_le_bytes());
  Some(out)
}

/// Strips upstream metadata and stamps `Botge` provenance onto rendered PNG or WebP bytes.
///
/// Falls back to the original buffer if the container cannot be rewritten cleanly.
pub(super) fn stamp_output(bytes: Vec<u8>, filename: &str) -> Vec<u8> {
  let ext = std::path::Path::new(filename).extension();
  if ext.is_some_and(|e| e.eq_ignore_ascii_case("png")) {
    rewrite_png(&bytes).unwrap_or(bytes)
  } else if ext.is_some_and(|e| e.eq_ignore_ascii_case("webp")) {
    rewrite_webp(&bytes).unwrap_or(bytes)
  } else {
    bytes
  }
}

#[cfg(test)]
mod tests;
