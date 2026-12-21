//! Column and overlay slot map for one to four compose emotes.

use core::{error::Error, fmt};

/// Minimum emotes in one compose rollout.
pub const MIN_EMOTES: usize = 1;

/// Maximum emotes in one compose rollout.
pub const MAX_EMOTES: usize = 4;

/// Maximum certified horizontal column nudge (10 mm).
pub const MAX_COLUMN_NUDGE_M: f64 = 1.0 / 100.0;

/// Maximum certified pitch velocity kick magnitude at `park_regulate` entry (0.5 rad/s).
pub const MAX_PARK_KICK_RAD_S: f64 = 1.0 / 2.0;

const COL_SPACING: f64 = 13.0 / 100.0;
const LAYER_STEP_Y: f64 = -11.0 / 500.0;
const STAGE_Y: f64 = -21.0 / 50.0;
const PLACE_Z: f64 = 7.0 / 100.0;
const BAG_X: f64 = -2.0 / 5.0;
const BAG_Y: f64 = -1.0 / 10.0;
const BAG_HALF_X: f64 = 13.0 / 200.0;
const BAG_HALF_Y: f64 = 11.0 / 200.0;

/// One emote's bag pickup and stage placement.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct PlannedSlot {
  /// Position in the request.
  pub index: u8,
  /// Stage column, starting at 0.
  pub column: u8,
  /// Overlay layer inside the column.
  pub layer: u8,
  /// Whether this tile stacks on the preceding base.
  pub overlay: bool,
  /// Bag pickup point in meters.
  pub bag_xyz: [f64; 3],
  /// Stage placement point in meters.
  pub stage_xyz: [f64; 3],
}

/// `overlays` was empty or longer than [`MAX_EMOTES`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LayoutError;

impl fmt::Display for LayoutError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str("Choose between 1 and 4 emotes.")
  }
}

impl Error for LayoutError {}

/// Assigns column and layer slots, matching `/emote-compose` stacking.
///
/// A leading overlay opens column 0. Later overlays stack on the current column. Every other
/// emote opens the next column at layer 0.
///
/// # Errors
///
/// Returns [`LayoutError`] when `overlays` is empty or longer than four.
pub fn plan_layout(overlays: &[bool]) -> Result<(u8, Vec<PlannedSlot>), LayoutError> {
  if !(MIN_EMOTES..=MAX_EMOTES).contains(&overlays.len()) {
    return Err(LayoutError);
  }
  let mut column: u8 = 0;
  let mut layer: u8 = 0;
  let mut started = false;
  let mut assigned = Vec::with_capacity(overlays.len());
  for (index, overlay) in overlays.iter().copied().enumerate() {
    if !overlay || !started {
      if started {
        column += 1;
      }
      started = true;
      layer = 0;
    } else {
      layer += 1;
    }
    let index = u8::try_from(index).unwrap_or(0);
    assigned.push((index, column, layer, overlay));
  }
  let num_columns = column + 1;
  let center = f64::from(num_columns - 1) / 2.0;
  let slots = assigned
    .into_iter()
    .map(|(index, column, layer, overlay)| PlannedSlot {
      index,
      column,
      layer,
      overlay,
      bag_xyz: bag_xyz(index),
      stage_xyz: [
        (f64::from(column) - center) * COL_SPACING,
        LAYER_STEP_Y.mul_add(f64::from(layer), STAGE_Y),
        PLACE_Z,
      ],
    })
    .collect();
  Ok((num_columns, slots))
}

fn bag_xyz(index: u8) -> [f64; 3] {
  let x_offset = if index % 2 == 0 {
    -BAG_HALF_X
  } else {
    BAG_HALF_X
  };
  let y_offset = if index < 2 { -BAG_HALF_Y } else { BAG_HALF_Y };
  [BAG_X + x_offset, BAG_Y + y_offset, PLACE_Z]
}

/// Assigns column and layer slots with optional certified per-column horizontal nudges.
///
/// # Errors
///
/// Returns [`LayoutError`] when `overlays` is invalid, `column_nudges_m` has the wrong length, or
/// any nudge is non-finite or exceeds [`MAX_COLUMN_NUDGE_M`].
pub fn plan_layout_with_nudges(
  overlays: &[bool],
  column_nudges_m: Option<&[f64]>,
) -> Result<(u8, Vec<PlannedSlot>), LayoutError> {
  let (num_columns, mut slots) = plan_layout(overlays)?;
  let Some(nudges) = column_nudges_m else {
    return Ok((num_columns, slots));
  };
  if nudges.len() != usize::from(num_columns)
    || nudges
      .iter()
      .any(|dx| !dx.is_finite() || dx.abs() > MAX_COLUMN_NUDGE_M)
  {
    return Err(LayoutError);
  }
  for slot in &mut slots {
    if let Some(&dx) = nudges.get(usize::from(slot.column)) {
      slot.stage_xyz[0] += dx;
    }
  }
  Ok((num_columns, slots))
}

/// Returns every pick permutation respecting base-before-overlay order, sorted lexicographically.
///
/// # Errors
///
/// Returns [`LayoutError`] when `overlays` is empty or longer than [`MAX_EMOTES`].
pub fn legal_pick_orders(overlays: &[bool]) -> Result<Vec<Vec<u8>>, LayoutError> {
  let (_num_columns, slots) = plan_layout(overlays)?;
  let mut predecessors: Vec<(usize, usize)> = Vec::new();
  for slot in &slots {
    if slot.layer > 0
      && let Some(prev) = slots
        .iter()
        .find(|cand| cand.column == slot.column && cand.layer == slot.layer - 1)
    {
      predecessors.push((usize::from(prev.index), usize::from(slot.index)));
    }
  }
  let n = slots.len();
  let mut current = Vec::with_capacity(n);
  let mut used = vec![false; n];
  let mut out = Vec::new();
  permute_legal(n, &predecessors, &mut used, &mut current, &mut out);
  Ok(out)
}

fn permute_legal(
  n: usize,
  predecessors: &[(usize, usize)],
  used: &mut [bool],
  current: &mut Vec<u8>,
  out: &mut Vec<Vec<u8>>,
) {
  if current.len() == n {
    let mut pos = vec![0usize; n];
    for (step, &idx) in current.iter().enumerate() {
      if let Some(slot) = pos.get_mut(usize::from(idx)) {
        *slot = step;
      }
    }
    let valid = predecessors
      .iter()
      .all(|&(pred, child)| pos.get(pred) < pos.get(child));
    if valid {
      out.push(current.clone());
    }
    return;
  }
  for i in 0..n {
    if used.get(i).copied().unwrap_or(true) {
      continue;
    }
    if let Some(flag) = used.get_mut(i) {
      *flag = true;
    }
    current.push(u8::try_from(i).unwrap_or(0));
    permute_legal(n, predecessors, used, current, out);
    current.pop();
    if let Some(flag) = used.get_mut(i) {
      *flag = false;
    }
  }
}

#[cfg(test)]
mod tests;
