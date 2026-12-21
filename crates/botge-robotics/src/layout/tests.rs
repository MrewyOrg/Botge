//! Checks every overlay pattern against the closed-form slot map.

#![expect(
  clippy::indexing_slicing,
  clippy::missing_panics_doc,
  clippy::unwrap_used,
  reason = "Fixture errors and assertion panics describe test failures"
)]

use super::{LayoutError, plan_layout};

fn stage(column: f64, layer: f64, columns: f64) -> [f64; 3] {
  let center = (columns - 1.0) / 2.0;
  [
    (column - center) * (13.0 / 100.0),
    (-11.0_f64 / 500.0).mul_add(layer, -21.0 / 50.0),
    7.0 / 100.0,
  ]
}

fn bag(index: u8) -> [f64; 3] {
  let x_offset = if index % 2 == 0 {
    -13.0 / 200.0
  } else {
    13.0 / 200.0
  };
  let y_offset = if index < 2 {
    -11.0 / 200.0
  } else {
    11.0 / 200.0
  };
  [-2.0 / 5.0 + x_offset, -1.0 / 10.0 + y_offset, 7.0 / 100.0]
}

#[test]
fn places_every_pattern_of_one_to_four_emotes() {
  for length in 1..=4 {
    let patterns = 1u32 << length;
    for mask in 0..patterns {
      let overlays: Vec<bool> = (0..length).map(|bit| mask & (1 << bit) != 0).collect();
      let (columns, slots) = plan_layout(&overlays).unwrap();
      assert_eq!(slots.len(), length);
      let mut column = -1i16;
      let mut layer = 0i16;
      for (index, overlay) in overlays.iter().copied().enumerate() {
        if !overlay || column < 0 {
          column += 1;
          layer = 0;
        } else {
          layer += 1;
        }
        let slot = slots[index];
        assert_eq!(slot.index, u8::try_from(index).unwrap());
        assert_eq!(slot.column, u8::try_from(column).unwrap());
        assert_eq!(slot.layer, u8::try_from(layer).unwrap());
        assert_eq!(slot.overlay, overlay);
        assert_eq!(slot.bag_xyz, bag(slot.index));
        assert_eq!(
          slot.stage_xyz,
          stage(
            f64::from(slot.column),
            f64::from(slot.layer),
            f64::from(columns)
          )
        );
      }
      assert_eq!(columns, u8::try_from(column + 1).unwrap());
    }
  }
}

#[test]
fn rejects_empty_and_oversized_patterns() {
  assert_eq!(plan_layout(&[]).unwrap_err(), LayoutError);
  assert_eq!(plan_layout(&[false; 5]).unwrap_err(), LayoutError);
  assert_eq!(LayoutError.to_string(), "Choose between 1 and 4 emotes.");
}

#[test]
fn leading_overlay_opens_column_zero() {
  let (columns, slots) = plan_layout(&[true, true, false]).unwrap();
  assert_eq!(columns, 2);
  assert_eq!(
    slots
      .iter()
      .map(|slot| (slot.column, slot.layer, slot.overlay))
      .collect::<Vec<_>>(),
    vec![(0, 0, true), (0, 1, true), (1, 0, false)]
  );
}

#[test]
fn validates_nudges_and_legal_pick_orders() {
  let (cols, plain) = super::plan_layout_with_nudges(&[false, true], None).unwrap();
  assert_eq!(cols, 1);
  assert_eq!(plain, plan_layout(&[false, true]).unwrap().1);
  assert_eq!(
    super::plan_layout_with_nudges(&[false], Some(&[f64::NAN])).unwrap_err(),
    LayoutError
  );
  assert_eq!(
    super::plan_layout_with_nudges(&[false], Some(&[0.02])).unwrap_err(),
    LayoutError
  );
  assert_eq!(
    super::plan_layout_with_nudges(&[false], Some(&[])).unwrap_err(),
    LayoutError
  );
  assert_eq!(super::legal_pick_orders(&[]).unwrap_err(), LayoutError);
  assert_eq!(
    super::legal_pick_orders(&[false, true]).unwrap(),
    vec![vec![0, 1]]
  );
  assert_eq!(
    super::legal_pick_orders(&[false, true, false, true])
      .unwrap()
      .len(),
    6
  );
}
