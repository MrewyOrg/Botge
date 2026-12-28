//! Unit tests for `botge_tui::graphics`.
#![expect(
  clippy::missing_panics_doc,
  reason = "unit tests assert protocol outputs and animation timing directly"
)]

use crate::config::GraphicsPreference;

use super::{
  AnimationClock, DEFAULT_BG_RGB, EnvSnapshot, GraphicsProtocol, detect_protocol,
  encode_halfblocks, encode_kitty, encode_sixel, kitty_delete_sequence,
};

#[test]
fn detects_graphics_protocols_from_preferences_and_env() {
  let empty = EnvSnapshot::default();
  assert_eq!(
    detect_protocol(GraphicsPreference::Kitty, &empty),
    GraphicsProtocol::Kitty
  );
  assert_eq!(
    detect_protocol(GraphicsPreference::Sixel, &empty),
    GraphicsProtocol::Sixel
  );
  assert_eq!(
    detect_protocol(GraphicsPreference::Halfblocks, &empty),
    GraphicsProtocol::HalfBlocks
  );
  assert_eq!(
    detect_protocol(GraphicsPreference::None, &empty),
    GraphicsProtocol::None
  );
  assert_eq!(
    detect_protocol(GraphicsPreference::Auto, &empty),
    GraphicsProtocol::HalfBlocks
  );

  let kitty = EnvSnapshot {
    kitty_window_id: Some("1".to_owned()),
    ..EnvSnapshot::default()
  };
  assert_eq!(
    detect_protocol(GraphicsPreference::Auto, &kitty),
    GraphicsProtocol::Kitty
  );
  let ghostty = EnvSnapshot {
    term_program: Some("Ghostty".to_owned()),
    ..EnvSnapshot::default()
  };
  assert_eq!(
    detect_protocol(GraphicsPreference::Auto, &ghostty),
    GraphicsProtocol::Kitty
  );
  let wt = EnvSnapshot {
    wt_session: Some("abc".to_owned()),
    ..EnvSnapshot::default()
  };
  assert_eq!(
    detect_protocol(GraphicsPreference::Auto, &wt),
    GraphicsProtocol::Sixel
  );
  let foot = EnvSnapshot {
    term: Some("foot".to_owned()),
    ..EnvSnapshot::default()
  };
  assert_eq!(
    detect_protocol(GraphicsPreference::Auto, &foot),
    GraphicsProtocol::Sixel
  );

  for env in [
    EnvSnapshot {
      ghostty_resources_dir: Some("/g".to_owned()),
      ..EnvSnapshot::default()
    },
    EnvSnapshot {
      wezterm_executable: Some("/w".to_owned()),
      ..EnvSnapshot::default()
    },
    EnvSnapshot {
      term: Some("xterm-kitty".to_owned()),
      ..EnvSnapshot::default()
    },
    EnvSnapshot {
      term: Some("xterm-ghostty".to_owned()),
      ..EnvSnapshot::default()
    },
  ] {
    assert_eq!(
      detect_protocol(GraphicsPreference::Auto, &env),
      GraphicsProtocol::Kitty
    );
  }
  for env in [
    EnvSnapshot {
      term: Some("mlterm".to_owned()),
      ..EnvSnapshot::default()
    },
    EnvSnapshot {
      term: Some("yaft".to_owned()),
      ..EnvSnapshot::default()
    },
    EnvSnapshot {
      term_program: Some("iTerm.app".to_owned()),
      ..EnvSnapshot::default()
    },
  ] {
    assert_eq!(
      detect_protocol(GraphicsPreference::Auto, &env),
      GraphicsProtocol::Sixel
    );
  }
  assert_eq!(GraphicsProtocol::Kitty.label(), "Kitty");
  assert_eq!(GraphicsProtocol::Sixel.label(), "Sixel");
  assert_eq!(GraphicsProtocol::HalfBlocks.label(), "Half-blocks");
  assert_eq!(GraphicsProtocol::None.label(), "Off");
  let _captured = EnvSnapshot::from_env();
}

#[test]
fn encodes_halfblocks_kitty_and_sixel() {
  // 2x3 image: row 0 red, row 1 transparent, row 2 blue.
  let rgba = vec![
    255, 0, 0, 255, 0, 255, 0, 255, // row 0
    0, 0, 0, 0, 0, 0, 255, 128, // row 1
    0, 0, 255, 255, 255, 255, 255, 255, // row 2
  ];
  let grid = encode_halfblocks(&rgba, 2, 3, DEFAULT_BG_RGB);
  assert_eq!((grid.cols, grid.rows), (2, 2));
  assert_eq!(grid.cells.first().map(|cell| cell.top), Some((255, 0, 0)));
  assert_eq!(
    grid.cells.first().map(|cell| cell.bottom),
    Some(DEFAULT_BG_RGB)
  );
  // Bottom row of odd height falls back to bg.
  assert_eq!(
    grid.cells.get(2).map(|cell| cell.bottom),
    Some(DEFAULT_BG_RGB)
  );

  assert_eq!(encode_kitty(&[], 0, 0, 1, 1, 7), "");
  let kitty = encode_kitty(&rgba, 2, 3, 2, 2, 7);
  assert!(kitty.starts_with("\x1b_Ga=T,f=32,s=2,v=3,c=2,r=2,i=7,q=2,m=0;"));
  assert!(kitty.ends_with("\x1b\\"));
  assert_eq!(kitty_delete_sequence(7), "\x1b_Ga=d,d=i,i=7,q=2\x1b\\");

  // Multi-chunk Kitty payload (> 4096 base64 bytes).
  let big = vec![200_u8; 4096];
  let chunked = encode_kitty(&big, 32, 32, 4, 2, 9);
  assert!(chunked.contains("m=1;"));
  assert!(chunked.contains("\x1b_Gm=0;"));

  assert_eq!(encode_sixel(&[], 0, 0), "");
  let sixel = encode_sixel(&rgba, 2, 3);
  assert!(sixel.starts_with("\x1bP0;1;0q\"1;1;2;3"));
  assert!(sixel.ends_with("\x1b\\"));

  // Wide solid run triggers Sixel RLE (!N<ch>); 8-px tall triggers band separator `-`.
  let wide = [255_u8, 0, 0, 255].repeat(10);
  let rle = encode_sixel(&wide, 10, 1);
  assert!(rle.contains("!10"));
  let tall = [0_u8, 255, 0, 255].repeat(16);
  let banded = encode_sixel(&tall, 2, 8);
  assert!(banded.contains('-'));
  assert_eq!(encode_halfblocks(&[], 1, 1, DEFAULT_BG_RGB).cells.len(), 1);
  assert_eq!(
    encode_sixel(&[], 1, 1),
    "\x1bP0;1;0q\"1;1;1;1#0;2;0;0;0#1;2;0;0;33#2;2;0;0;66#3;2;0;0;100#4;2;0;33;0#5;2;0;33;33#6;2;0;33;66#7;2;0;33;100#8;2;0;66;0#9;2;0;66;33#10;2;0;66;66#11;2;0;66;100#12;2;0;100;0#13;2;0;100;33#14;2;0;100;66#15;2;0;100;100#16;2;33;0;0#17;2;33;0;33#18;2;33;0;66#19;2;33;0;100#20;2;33;33;0#21;2;33;33;33#22;2;33;33;66#23;2;33;33;100#24;2;33;66;0#25;2;33;66;33#26;2;33;66;66#27;2;33;66;100#28;2;33;100;0#29;2;33;100;33#30;2;33;100;66#31;2;33;100;100#32;2;66;0;0#33;2;66;0;33#34;2;66;0;66#35;2;66;0;100#36;2;66;33;0#37;2;66;33;33#38;2;66;33;66#39;2;66;33;100#40;2;66;66;0#41;2;66;66;33#42;2;66;66;66#43;2;66;66;100#44;2;66;100;0#45;2;66;100;33#46;2;66;100;66#47;2;66;100;100#48;2;100;0;0#49;2;100;0;33#50;2;100;0;66#51;2;100;0;100#52;2;100;33;0#53;2;100;33;33#54;2;100;33;66#55;2;100;33;100#56;2;100;66;0#57;2;100;66;33#58;2;100;66;66#59;2;100;66;100#60;2;100;100;0#61;2;100;100;33#62;2;100;100;66#63;2;100;100;100\x1b\\"
  );
}

#[test]
fn ticks_animation_clock() {
  let mut clock = AnimationClock::default();
  assert_eq!(clock.frame_index(0), 0);
  clock.select(Some("emote-1"));
  clock.select(Some("emote-1"));
  assert!(!clock.tick(50, &[100]));
  assert!(!clock.tick(50, &[100, 80]));
  assert_eq!(clock.frame_index(2), 0);
  assert!(clock.tick(50, &[100, 80]));
  assert_eq!(clock.frame_index(2), 1);
  assert!(clock.tick(90, &[100, 80]));
  assert_eq!(clock.frame_index(2), 0);
  clock.select(Some("emote-2"));
  assert_eq!(clock.frame_index(2), 0);
}
