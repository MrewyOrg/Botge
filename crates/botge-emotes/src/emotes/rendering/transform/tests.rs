//! Unit tests for canonical filter lowering in `transform`.

#![expect(
  clippy::missing_panics_doc,
  reason = "Assertion panics describe test failures"
)]

use super::*;

#[test]
fn dihedral_filters_cover_all_eight_group_elements() {
  assert_eq!(
    dihedral_filter(Dihedral {
      rot: 0,
      flip: false,
    }),
    None
  );
  assert_eq!(
    dihedral_filter(Dihedral {
      rot: 1,
      flip: false,
    }),
    Some("transpose=2")
  );
  assert_eq!(
    dihedral_filter(Dihedral {
      rot: 2,
      flip: false,
    }),
    Some("hflip,vflip")
  );
  assert_eq!(
    dihedral_filter(Dihedral {
      rot: 3,
      flip: false,
    }),
    Some("transpose=1")
  );
  assert_eq!(
    dihedral_filter(Dihedral { rot: 0, flip: true }),
    Some("hflip")
  );
  assert_eq!(
    dihedral_filter(Dihedral { rot: 1, flip: true }),
    Some("transpose=0")
  );
  assert_eq!(
    dihedral_filter(Dihedral { rot: 2, flip: true }),
    Some("vflip")
  );
  assert_eq!(
    dihedral_filter(Dihedral { rot: 3, flip: true }),
    Some("transpose=3")
  );
}

#[test]
fn color_filters_follow_canonical_stage_order() {
  assert_eq!(
    color_filters(ColorTransform::default()),
    Vec::<String>::new()
  );

  let combined = ColorTransform {
    invert: true,
    grayscale: true,
    hue_deg: 180,
    tint: Some(Rgb {
      r: 255,
      g: 128,
      b: 0,
    }),
    opacity_bps: 5_000,
  };
  let stages = color_filters(combined);
  assert_eq!(stages.len(), 5);
  assert!(
    stages
      .first()
      .is_some_and(|s| s.starts_with("colorchannelmixer=rr="))
  );
  assert!(stages.get(1).is_some_and(|s| s.contains("0.2126")));
  assert!(stages.get(2).is_some_and(|s| s.contains("rr=1.000000:gg=")));
  assert_eq!(
    stages.get(3).map(String::as_str),
    Some("negate=negate_alpha=0")
  );
  assert_eq!(
    stages.get(4).map(String::as_str),
    Some("colorchannelmixer=aa=0.5000")
  );
}

#[test]
fn temporal_filters_handle_static_frozen_and_looped_streams() {
  assert_eq!(
    temporal_filters(TemporalTransform::default(), None, 1, None),
    Vec::<String>::new()
  );

  assert_eq!(
    temporal_filters(
      TemporalTransform::Frozen { num: 0, den: 1 },
      Some(500),
      5,
      Some(1000)
    ),
    vec!["trim=start_frame=0:end_frame=1,setpts=PTS-STARTPTS"]
  );
  assert_eq!(
    temporal_filters(
      TemporalTransform::Frozen { num: 1, den: 2 },
      Some(500),
      5,
      None
    ),
    vec!["trim=start_frame=2:end_frame=3,setpts=PTS-STARTPTS"]
  );
  assert_eq!(
    temporal_filters(
      TemporalTransform::Frozen { num: 1, den: 0 },
      Some(500),
      5,
      None
    ),
    vec!["trim=start_frame=0:end_frame=1,setpts=PTS-STARTPTS"]
  );

  assert_eq!(
    temporal_filters(TemporalTransform::default(), Some(500), 3, None),
    Vec::<String>::new()
  );
  assert_eq!(
    temporal_filters(TemporalTransform::default(), Some(500), 3, Some(500)),
    Vec::<String>::new()
  );

  assert_eq!(
    temporal_filters(
      TemporalTransform::Playing {
        speed_num: 2,
        speed_den: 1,
        reversed: true,
        loops: 2,
      },
      Some(400),
      4,
      Some(1200)
    ),
    vec![
      "reverse",
      "loop=loop=5:size=4:start=0",
      "settb=1/1000,setpts=(PTS-STARTPTS)*1/2",
    ]
  );

  assert_eq!(
    temporal_filters(
      TemporalTransform::Playing {
        speed_num: 1,
        speed_den: 1,
        reversed: false,
        loops: 1,
      },
      Some(300),
      3,
      Some(900)
    ),
    vec![
      "loop=loop=2:size=3:start=0",
      "settb=1/1000,setpts=PTS-STARTPTS",
    ]
  );
}
