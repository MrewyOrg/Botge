#![expect(
  clippy::missing_panics_doc,
  reason = "Assertion panics describe test failures"
)]

use std::collections::BTreeMap;

use botge_domain::emotes::{Emote, Source};

use super::*;
use crate::Condition;

fn emote(id: &str, name: &str) -> Emote {
  Emote {
    id: id.into(),
    name: name.into(),
    source: Source::SevenTv,
    image: format!("https://cdn.7tv.app/emote/{id}/1x.webp"),
    sizes: BTreeMap::new(),
    animated: false,
    overlaying: false,
    tags: Vec::new(),
    added: false,
  }
}

struct FailAfter(usize);

impl fmt::Write for FailAfter {
  fn write_str(&mut self, _s: &str) -> fmt::Result {
    if self.0 == 0 {
      return Err(fmt::Error);
    }
    self.0 -= 1;
    Ok(())
  }
}

#[test]
fn captions_strip_backticks_and_format_hints() {
  let ea = emote("1", "KEK`W");
  let eb = emote("2", "Pepega");
  let base = emote("3", "PogU");
  let ov = emote("4", "Fire");
  let sel = ReactionSelection {
    emote_a: &ea,
    emote_b: &eb,
    base: &base,
    overlay: &ov,
    reaction_name: "Diels-Alder".into(),
    condition_used: Condition::Heat,
    substrate_a_name: "1,3-butadiene".into(),
    substrate_b_name: "maleic anhydride".into(),
    product_formula: "C8H8O3".into(),
    product_mw: 152.15,
    product_ihd: 5,
    delta_rings: 1,
    delta_pi: -2,
    diagram_png: None,
    quantum_note: None,
  };
  assert_eq!(
    sel.to_string(),
    "`KEKW` (1,3-butadiene) + `Pepega` (maleic anhydride) —[heat · Diels-Alder]→ `PogU` + `Fire` (C8H8O3, MW 152.15, IHD 5, ΔR+1/Δπ-2)..."
  );
  let ring_only = ReactionSelection {
    delta_rings: 1,
    delta_pi: 0,
    ..sel.clone()
  };
  assert!(ring_only.to_string().contains("IHD 5, ΔR+1)"));
  let pi_only = ReactionSelection {
    delta_rings: 0,
    delta_pi: -1,
    ..sel.clone()
  };
  assert!(pi_only.to_string().contains("IHD 5, Δπ-1)"));
  let conserved = ReactionSelection {
    delta_rings: 0,
    delta_pi: 0,
    ..sel.clone()
  };
  assert!(conserved.to_string().contains("MW 152.15, IHD 5)"));
  let quantum_sel = ReactionSelection {
    quantum_note: Some("Grover-5 + Hückel-4".into()),
    ..sel
  };
  assert!(
    quantum_sel
      .to_string()
      .ends_with(" · Grover-5 + Hückel-4...")
  );
  let short_buf = format!("{quantum_sel}");
  assert!(short_buf.contains("Diels-Alder"));
  let mut exact = String::new();
  assert_eq!(
    fmt::Write::write_fmt(&mut exact, format_args!("{quantum_sel}")),
    Ok(())
  );
  assert_eq!(exact, short_buf);

  for sel_ref in [&quantum_sel, &ring_only, &pi_only, &conserved] {
    let mut errors = 0_usize;
    for limit in 0..=40 {
      match fmt::Write::write_fmt(&mut FailAfter(limit), format_args!("{sel_ref}")) {
        Err(fmt::Error) => errors += 1,
        Ok(()) => break,
      }
    }
    assert!(errors > 0);
  }
}

#[test]
fn no_reaction_report_formats_with_and_without_hint() {
  let ea = emote("1", "KEK`W");
  let eb = emote("2", "Pepega");
  let report = NoReactionReport {
    emote_a: &ea,
    emote_b: &eb,
    substrate_a_name: "1,3-butadiene".into(),
    substrate_a_group: "conjugated diene".into(),
    substrate_b_name: "maleic anhydride".into(),
    substrate_b_group: "cyclic dienophile".into(),
    reason: "Needs heat.".into(),
    hint_condition: Some(Condition::Heat),
    hint_reaction: Some("Diels-Alder".into()),
  };
  let rendered = report.to_string();
  assert!(rendered.contains("`KEKW`"));
  assert!(rendered.contains("Maybe `heat` (Diels-Alder) would work instead..."));

  let no_hint = NoReactionReport {
    hint_condition: None,
    hint_reaction: None,
    ..report
  };
  let no_hint_rendered = no_hint.to_string();
  assert!(no_hint_rendered.contains("`KEKW`"));
  assert!(!no_hint_rendered.contains("Hint:"));
  assert_eq!(
    fmt::Write::write_fmt(&mut FailAfter(0), format_args!("{no_hint}")),
    Err(fmt::Error)
  );
  let mut report_buf = String::new();
  assert_eq!(
    fmt::Write::write_fmt(&mut report_buf, format_args!("{no_hint}")),
    Ok(())
  );
  assert_eq!(
    fmt::Write::write_fmt(&mut FailAfter(1), format_args!("{no_hint}")),
    Err(fmt::Error)
  );
}
