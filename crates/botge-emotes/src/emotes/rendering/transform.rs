//! Lowers canonical `BotgeLang` transforms into alpha-preserving `FFmpeg` filter stages.

use botge_lang::{ColorTransform, Dihedral, Rgb, TemporalTransform};

/// Maps a canonical dihedral `D4` element (`flipH` before CCW `rot * 90` deg) to `FFmpeg` filters.
pub(super) const fn dihedral_filter(dihedral: Dihedral) -> Option<&'static str> {
  match (dihedral.rot, dihedral.flip) {
    (1, false) => Some("transpose=2"),
    (2, false) => Some("hflip,vflip"),
    (3, false) => Some("transpose=1"),
    (0, true) => Some("hflip"),
    (1, true) => Some("transpose=0"),
    (2, true) => Some("vflip"),
    (3, true) => Some("transpose=3"),
    _ => None,
  }
}

/// Evaluates one W3C `hueRotate` matrix entry `base + c_coeff * cos + s_coeff * sin`.
const fn hue_entry(base: f64, c_coeff: f64, s_coeff: f64, cos: f64, sin: f64) -> f64 {
  s_coeff.mul_add(sin, c_coeff.mul_add(cos, base))
}

/// Lowers canonical color adjustments in fixed `hue -> grayscale -> tint -> invert -> opacity` order.
///
/// Every stage operates on `rgba` without discarding alpha.
pub(super) fn color_filters(color: ColorTransform) -> Vec<String> {
  let mut filters = Vec::new();
  let hue_deg = color.hue_deg % 360;
  if hue_deg != 0 {
    let rad = f64::from(hue_deg).to_radians();
    let cos = rad.cos();
    let sin = rad.sin();
    let rr = hue_entry(0.213, 0.787, -0.213, cos, sin);
    let rg = hue_entry(0.715, -0.715, -0.715, cos, sin);
    let rb = hue_entry(0.072, -0.072, 0.928, cos, sin);
    let gr = hue_entry(0.213, -0.213, 0.143, cos, sin);
    let gg = hue_entry(0.715, 0.285, 0.140, cos, sin);
    let gb = hue_entry(0.072, -0.072, -0.283, cos, sin);
    let br = hue_entry(0.213, -0.213, -0.787, cos, sin);
    let bg = hue_entry(0.715, -0.715, 0.715, cos, sin);
    let bb = hue_entry(0.072, 0.928, 0.072, cos, sin);
    filters.push(format!(
      "colorchannelmixer=rr={rr:.6}:rg={rg:.6}:rb={rb:.6}:gr={gr:.6}:gg={gg:.6}:gb={gb:.6}:br={br:.6}:bg={bg:.6}:bb={bb:.6}"
    ));
  }
  if color.grayscale {
    filters.push(
      "colorchannelmixer=rr=0.2126:rg=0.7152:rb=0.0722:gr=0.2126:gg=0.7152:gb=0.0722:br=0.2126:bg=0.7152:bb=0.0722"
        .to_owned(),
    );
  }
  if let Some(Rgb { r, g, b }) = color.tint {
    let rr = f64::from(r) / 255.0;
    let gg = f64::from(g) / 255.0;
    let bb = f64::from(b) / 255.0;
    filters.push(format!(
      "colorchannelmixer=rr={rr:.6}:gg={gg:.6}:bb={bb:.6}"
    ));
  }
  if color.invert {
    filters.push("negate=negate_alpha=0".to_owned());
  }
  if color.opacity_bps < 10_000 {
    let alpha = f64::from(color.opacity_bps) / 10_000.0;
    filters.push(format!("colorchannelmixer=aa={alpha:.4}"));
  }
  filters
}

/// Lowers canonical temporal transforms and extends short animations across `composition_duration_ms`.
///
/// Always orders `reverse` before `loop`, and `loop` before `settb=1/1000,setpts=...`, so
/// variable-frame-rate cycle boundaries scale cleanly in `FFmpeg`.
pub(super) fn temporal_filters(
  temporal: TemporalTransform,
  raw_duration_ms: Option<u64>,
  frames: usize,
  composition_duration_ms: Option<u64>,
) -> Vec<String> {
  if raw_duration_ms.is_none() {
    return Vec::new();
  }
  let mut filters = Vec::new();
  match temporal {
    TemporalTransform::Frozen { num, den } => {
      let max_idx = frames.saturating_sub(1) as u64;
      let idx = if den == 0 {
        0
      } else {
        (u64::from(num).saturating_mul(max_idx) + u64::from(den) / 2) / u64::from(den)
      }
      .min(max_idx);
      let end = idx + 1;
      filters.push(format!(
        "trim=start_frame={idx}:end_frame={end},setpts=PTS-STARTPTS"
      ));
    }
    TemporalTransform::Playing {
      speed_num,
      speed_den,
      reversed,
      loops,
    } => {
      let single_cycle_ms = temporal
        .single_cycle_duration_ms(raw_duration_ms)
        .unwrap_or(1)
        .max(1);
      let target_ms =
        composition_duration_ms.unwrap_or_else(|| single_cycle_ms.saturating_mul(u64::from(loops)));
      let total_cycles = target_ms.div_ceil(single_cycle_ms).max(u64::from(loops));
      let extra_loops = total_cycles.saturating_sub(1);
      if reversed {
        filters.push("reverse".to_owned());
      }
      if extra_loops > 0 {
        filters.push(format!("loop=loop={extra_loops}:size={frames}:start=0"));
      }
      if speed_num != speed_den && speed_num > 0 {
        filters.push(format!(
          "settb=1/1000,setpts=(PTS-STARTPTS)*{speed_den}/{speed_num}"
        ));
      } else if reversed || extra_loops > 0 {
        filters.push("settb=1/1000,setpts=PTS-STARTPTS".to_owned());
      }
    }
  }
  filters
}

#[cfg(test)]
mod tests;
