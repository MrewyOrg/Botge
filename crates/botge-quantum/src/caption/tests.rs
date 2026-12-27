//! Checks that captions name the circuit and both emotes without breaking inline code.

#![expect(
  clippy::missing_panics_doc,
  reason = "Assertion panics describe test failures"
)]

use botge_domain::emotes::{Emote, Source};

use crate::{Selection, Steps};

fn emote(name: &str) -> Emote {
  Emote {
    id: "1".into(),
    name: name.into(),
    source: Source::SevenTv,
    image: String::new(),
    sizes: std::collections::BTreeMap::default(),
    animated: false,
    overlaying: false,
    tags: Vec::new(),
    added: false,
  }
}

#[test]
fn names_the_circuit_and_both_emotes() {
  let (base, overlay) = (emote("Wave"), emote("Hat"));
  let selection = Selection {
    base: &base,
    overlay: &overlay,
    qubits: 16,
    steps: Steps::default(),
    base_index: 0,
    overlay_index: 0,
    base_bits: 10,
    overlay_bits: 6,
  };
  assert_eq!(
    selection.to_string(),
    "One shot of a simulated 16-qubit spectral Bell circuit (3 steps) collapsed to `Wave`, \
     with `Hat` overlaid..."
  );
  let one = Selection {
    steps: Steps::try_from(1).unwrap_or_default(),
    qubits: 2,
    ..selection
  };
  assert!(
    one
      .to_string()
      .contains("2-qubit spectral Bell circuit (1 step)"),
    "{one}"
  );
}

#[test]
fn strips_backticks_and_truncates_long_names() {
  let (base, overlay) = (emote("`a`b`"), emote(&"x".repeat(150)));
  let caption = Selection {
    base: &base,
    overlay: &overlay,
    qubits: 3,
    steps: Steps::default(),
    base_index: 0,
    overlay_index: 0,
    base_bits: 2,
    overlay_bits: 1,
  }
  .to_string();
  assert!(caption.contains("collapsed to `ab`, with `"), "{caption}");
  assert!(
    caption.contains(&format!("`{}`", "x".repeat(100))),
    "{caption}"
  );
  assert!(!caption.contains(&"x".repeat(101)), "{caption}");
}
