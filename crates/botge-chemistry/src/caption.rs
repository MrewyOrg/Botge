//! Honest reaction captions and non-reactive explanations with sanitized emote names.

use core::fmt;

use crate::{NoReactionReport, ReactionSelection};

/// Discord emote and reaction names are capped at 100 code points inside inline captions.
const MAX_NAME_CHARS: usize = 100;

impl fmt::Display for ReactionSelection<'_> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(
      f,
      "`{}` ({}) + `{}` ({}) —[{} · {}]→ `{}` + `{}` ({}, MW {:.2}, IHD {}",
      Name(&self.emote_a.name),
      self.substrate_a_name,
      Name(&self.emote_b.name),
      self.substrate_b_name,
      self.condition_used,
      self.reaction_name,
      Name(&self.base.name),
      Name(&self.overlay.name),
      self.product_formula,
      self.product_mw,
      self.product_ihd,
    )?;
    match (self.delta_rings, self.delta_pi) {
      (0, 0) => {}
      (dr, 0) => write!(f, ", ΔR{dr:+}")?,
      (0, dp) => write!(f, ", Δπ{dp:+}")?,
      (dr, dp) => write!(f, ", ΔR{dr:+}/Δπ{dp:+}")?,
    }
    f.write_str(")")?;
    if let Some(note) = &self.quantum_note {
      write!(f, " · {note}...")?;
    } else {
      f.write_str("...")?;
    }
    Ok(())
  }
}

impl fmt::Display for NoReactionReport<'_> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(
      f,
      "`{}` ({} — {}) and `{}` ({} — {}) didn't seem to react: {}...",
      Name(&self.emote_a.name),
      self.substrate_a_name,
      self.substrate_a_group,
      Name(&self.emote_b.name),
      self.substrate_b_name,
      self.substrate_b_group,
      self.reason,
    )?;
    if let (Some(cond), Some(rxn)) = (self.hint_condition, &self.hint_reaction) {
      write!(f, " Maybe `{cond}` ({rxn}) would work instead...")?;
    }
    Ok(())
  }
}

struct Name<'a>(&'a str);

impl fmt::Display for Name<'_> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    self
      .0
      .chars()
      .filter(|&character| character != '`')
      .take(MAX_NAME_CHARS)
      .try_for_each(|character| fmt::Write::write_char(f, character))
  }
}

#[cfg(test)]
mod tests;
