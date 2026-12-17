//! Column and overlay slot map for one to four compose emotes.

use core::{error::Error, fmt};

/// Minimum emotes in one compose rollout.
pub const MIN_EMOTES: usize = 1;

/// Maximum emotes in one compose rollout.
pub const MAX_EMOTES: usize = 4;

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

#[cfg(test)]
mod tests;
