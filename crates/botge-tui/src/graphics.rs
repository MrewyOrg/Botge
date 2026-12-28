//! Zero-unsafe terminal image protocol detection, encoders, and animation clock.

use std::fmt::Write as _;

use base64::{Engine as _, engine::general_purpose::STANDARD};

use crate::config::GraphicsPreference;

/// Maximum raw base64 payload bytes carried per Kitty graphics escape chunk.
const KITTY_CHUNK_SIZE: usize = 4096;
/// Alpha threshold below which pixels are treated as transparent.
const ALPHA_CUTOFF: u8 = 16;
/// Default dark background RGB used when compositing transparent pixels in half-block mode.
pub const DEFAULT_BG_RGB: (u8, u8, u8) = (24, 24, 30);

/// Active terminal graphics protocol selected at runtime.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GraphicsProtocol {
  /// Kitty graphics protocol (Kitty, Ghostty, `WezTerm`).
  Kitty,
  /// Sixel graphics protocol (foot, Windows Terminal, iTerm2).
  Sixel,
  /// Native 24-bit Unicode upper half-block (`▀`) cells.
  HalfBlocks,
  /// Image previews disabled.
  None,
}

impl GraphicsProtocol {
  /// Short label displayed in the status bar and settings modal.
  #[must_use]
  pub const fn label(self) -> &'static str {
    match self {
      Self::Kitty => "Kitty",
      Self::Sixel => "Sixel",
      Self::HalfBlocks => "Half-blocks",
      Self::None => "Off",
    }
  }
}

/// Snapshot of terminal-identifying environment variables for pure detection tests.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct EnvSnapshot {
  /// Value of `TERM`.
  pub term: Option<String>,
  /// Value of `TERM_PROGRAM`.
  pub term_program: Option<String>,
  /// Value of `KITTY_WINDOW_ID`.
  pub kitty_window_id: Option<String>,
  /// Value of `GHOSTTY_RESOURCES_DIR`.
  pub ghostty_resources_dir: Option<String>,
  /// Value of `WEZTERM_EXECUTABLE`.
  pub wezterm_executable: Option<String>,
  /// Value of `WT_SESSION`.
  pub wt_session: Option<String>,
  /// Value of `COLORTERM`.
  pub colorterm: Option<String>,
}

impl EnvSnapshot {
  /// Captures the relevant terminal environment variables from the current process.
  #[must_use]
  pub fn from_env() -> Self {
    let read = |key: &str| std::env::var(key).ok();
    Self {
      term: read("TERM"),
      term_program: read("TERM_PROGRAM"),
      kitty_window_id: read("KITTY_WINDOW_ID"),
      ghostty_resources_dir: read("GHOSTTY_RESOURCES_DIR"),
      wezterm_executable: read("WEZTERM_EXECUTABLE"),
      wt_session: read("WT_SESSION"),
      colorterm: read("COLORTERM"),
    }
  }
}

/// Resolves the effective terminal graphics protocol from preference and environment.
#[must_use]
pub fn detect_protocol(preference: GraphicsPreference, env: &EnvSnapshot) -> GraphicsProtocol {
  match preference {
    GraphicsPreference::Kitty => return GraphicsProtocol::Kitty,
    GraphicsPreference::Sixel => return GraphicsProtocol::Sixel,
    GraphicsPreference::Halfblocks => return GraphicsProtocol::HalfBlocks,
    GraphicsPreference::None => return GraphicsProtocol::None,
    GraphicsPreference::Auto => {}
  }
  let term = env.term.as_deref().unwrap_or_default().to_ascii_lowercase();
  let program = env
    .term_program
    .as_deref()
    .unwrap_or_default()
    .to_ascii_lowercase();
  if env.kitty_window_id.is_some()
    || env.ghostty_resources_dir.is_some()
    || env.wezterm_executable.is_some()
    || term.contains("kitty")
    || term.contains("ghostty")
    || matches!(program.as_str(), "wezterm" | "ghostty" | "kitty")
  {
    return GraphicsProtocol::Kitty;
  }
  if env.wt_session.is_some()
    || term.contains("foot")
    || term.contains("mlterm")
    || term.contains("yaft")
    || program == "iterm.app"
  {
    return GraphicsProtocol::Sixel;
  }
  GraphicsProtocol::HalfBlocks
}

/// One terminal cell containing two vertically stacked truecolor pixels via `▀`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HalfBlockCell {
  /// Upper pixel RGB color (rendered as foreground).
  pub top: (u8, u8, u8),
  /// Lower pixel RGB color (rendered as background).
  pub bottom: (u8, u8, u8),
}

/// Grid of [`HalfBlockCell`] entries ready to paint into a `ratatui::buffer::Buffer`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HalfBlockGrid {
  /// Number of terminal columns.
  pub cols: u16,
  /// Number of terminal rows.
  pub rows: u16,
  /// Row-major cell array (`rows * cols` elements).
  pub cells: Vec<HalfBlockCell>,
}

/// Alpha-composites a single RGBA pixel onto `bg`.
fn composite_pixel(rgba: &[u8], idx: usize, bg: (u8, u8, u8)) -> (u8, u8, u8) {
  let Some(px) = rgba.get(idx..idx + 4) else {
    return bg;
  };
  let (Some(&r), Some(&g), Some(&b), Some(&a)) = (px.first(), px.get(1), px.get(2), px.get(3))
  else {
    return bg;
  };
  let alpha = u16::from(a);
  let inv = 255_u16.saturating_sub(alpha);
  let blend = |fg: u8, bg_c: u8| -> u8 {
    let mixed = (u16::from(fg) * alpha + u16::from(bg_c) * inv + 127) / 255;
    u8::try_from(mixed.min(255)).unwrap_or(255)
  };
  (blend(r, bg.0), blend(g, bg.1), blend(b, bg.2))
}

/// Converts an RGBA8 image into a grid of truecolor Unicode half-block cells.
#[must_use]
pub fn encode_halfblocks(rgba: &[u8], width: u32, height: u32, bg: (u8, u8, u8)) -> HalfBlockGrid {
  let w = usize::try_from(width).unwrap_or(0);
  let h = usize::try_from(height).unwrap_or(0);
  let rows_usize = h.div_ceil(2);
  let cols = u16::try_from(w).unwrap_or(u16::MAX);
  let rows = u16::try_from(rows_usize).unwrap_or(u16::MAX);
  let mut cells = Vec::with_capacity(w.saturating_mul(rows_usize));
  for row in 0..rows_usize {
    let y_top = row * 2;
    let y_bot = y_top + 1;
    for x in 0..w {
      let top_idx = (y_top * w + x) * 4;
      let top = composite_pixel(rgba, top_idx, bg);
      let bottom = if y_bot < h {
        composite_pixel(rgba, (y_bot * w + x) * 4, bg)
      } else {
        bg
      };
      cells.push(HalfBlockCell { top, bottom });
    }
  }
  HalfBlockGrid { cols, rows, cells }
}

/// Encodes an RGBA8 image using chunked Kitty graphics protocol escape sequences.
///
/// The emitted payload uses image ID `image_id` so subsequent frames replace the previous image
/// without leaking terminal graphics memory.
#[must_use]
pub fn encode_kitty(
  rgba: &[u8],
  width: u32,
  height: u32,
  cols: u16,
  rows: u16,
  image_id: u32,
) -> String {
  let encoded = STANDARD.encode(rgba);
  let bytes = encoded.as_bytes();
  if bytes.is_empty() {
    return String::new();
  }
  let mut out = String::with_capacity(encoded.len() + 128);
  let mut offset = 0_usize;
  let mut first = true;
  while offset < bytes.len() {
    let end = offset.saturating_add(KITTY_CHUNK_SIZE).min(bytes.len());
    let more = u8::from(end < bytes.len());
    let chunk = bytes
      .get(offset..end)
      .and_then(|slice| std::str::from_utf8(slice).ok())
      .unwrap_or_default();
    if first {
      let _written = write!(
        out,
        "\x1b_Ga=T,f=32,s={width},v={height},c={cols},r={rows},i={image_id},q=2,m={more};{chunk}\x1b\\"
      );
      first = false;
    } else {
      let _written = write!(out, "\x1b_Gm={more};{chunk}\x1b\\");
    }
    offset = end;
  }
  out
}

/// Returns the Kitty escape sequence that deletes a previously placed image by ID.
#[must_use]
pub fn kitty_delete_sequence(image_id: u32) -> String {
  format!("\x1b_Ga=d,d=i,i={image_id},q=2\x1b\\")
}

/// Quantizes an RGBA8 pixel to a 64-color (2 bits/channel) Sixel palette register (`0..=63`).
fn quantize_64(rgba: &[u8], idx: usize) -> Option<u8> {
  let px = rgba.get(idx..idx + 4)?;
  let (Some(&r), Some(&g), Some(&b), Some(&a)) = (px.first(), px.get(1), px.get(2), px.get(3))
  else {
    return None;
  };
  if a < ALPHA_CUTOFF {
    return None;
  }
  Some(((r >> 6) << 4) | ((g >> 6) << 2) | (b >> 6))
}

/// Emits a run-length-encoded Sixel character run into `out`.
fn write_sixel_run(out: &mut String, ch: char, count: usize) {
  if count >= 4 {
    let _written = write!(out, "!{count}{ch}");
  } else {
    for _ in 0..count {
      out.push(ch);
    }
  }
}

/// Encodes an RGBA8 image into a Sixel escape sequence using a fixed 64-color RGB cube.
#[must_use]
pub fn encode_sixel(rgba: &[u8], width: u32, height: u32) -> String {
  let img_width = usize::try_from(width).unwrap_or(0);
  let img_height = usize::try_from(height).unwrap_or(0);
  if img_width == 0 || img_height == 0 {
    return String::new();
  }
  let mut out = String::with_capacity(img_width.saturating_mul(img_height) + 512);
  // DCS P1;P2;P3 q with P2=1 (transparent background) and 1:1 raster attributes.
  let _written = write!(out, "\x1bP0;1;0q\"1;1;{width};{height}");
  for reg in 0_u8..64 {
    let red = u16::from((reg >> 4) & 3) * 100 / 3;
    let green = u16::from((reg >> 2) & 3) * 100 / 3;
    let blue = u16::from(reg & 3) * 100 / 3;
    let _written = write!(out, "#{reg};2;{red};{green};{blue}");
  }
  let mut band_y = 0_usize;
  while band_y < img_height {
    for reg in 0_u8..64 {
      let mut has_color = false;
      let mut run_char = '?';
      let mut run_len = 0_usize;
      for x in 0..img_width {
        let mut bits = 0_u8;
        for dy in 0..6_usize {
          let y = band_y + dy;
          if y >= img_height {
            break;
          }
          if quantize_64(rgba, (y * img_width + x) * 4) == Some(reg) {
            bits |= 1_u8 << dy;
          }
        }
        let ch = char::from(b'?' + bits);
        if bits != 0 && !has_color {
          let _written = write!(out, "#{reg}");
          has_color = true;
        }
        if !has_color {
          continue;
        }
        if run_len == 0 {
          run_char = ch;
          run_len = 1;
        } else if ch == run_char {
          run_len += 1;
        } else {
          write_sixel_run(&mut out, run_char, run_len);
          run_char = ch;
          run_len = 1;
        }
      }
      if has_color {
        write_sixel_run(&mut out, run_char, run_len);
        out.push('$');
      }
    }
    band_y += 6;
    if band_y < img_height {
      out.push('-');
    }
  }
  out.push_str("\x1b\\");
  out
}

/// Tracks active emote animation timing without busy-looping or drifting.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct AnimationClock {
  /// Identifier of the currently displayed emote.
  active_id: Option<String>,
  /// Index of the current frame.
  frame_index: usize,
  /// Milliseconds accumulated on the current frame.
  elapsed_ms: u32,
}

impl AnimationClock {
  /// Resets the clock when the selected emote changes.
  pub fn select(&mut self, emote_id: Option<&str>) {
    if self.active_id.as_deref() == emote_id {
      return;
    }
    self.active_id = emote_id.map(str::to_owned);
    self.frame_index = 0;
    self.elapsed_ms = 0;
  }

  /// Returns the current frame index clamped to `frame_count`.
  #[must_use]
  pub const fn frame_index(&self, frame_count: usize) -> usize {
    if frame_count == 0 {
      0
    } else {
      self.frame_index % frame_count
    }
  }

  /// Advances animation time by `delta_ms`; returns `true` when the active frame changed.
  pub fn tick(&mut self, delta_ms: u32, delays_ms: &[u32]) -> bool {
    if delays_ms.len() <= 1 {
      return false;
    }
    let idx = self.frame_index % delays_ms.len();
    let delay = delays_ms.get(idx).copied().unwrap_or(100).max(10);
    self.elapsed_ms = self.elapsed_ms.saturating_add(delta_ms);
    if self.elapsed_ms < delay {
      return false;
    }
    self.elapsed_ms = self.elapsed_ms.saturating_sub(delay);
    self.frame_index = (idx + 1) % delays_ms.len();
    true
  }
}

#[cfg(test)]
mod tests;
