//! The honest reply caption: which circuit measured the selection and what it selected.

use core::fmt;

use crate::Selection;

/// Longest emote name, in characters, that a caption repeats.
const MAX_NAME_CHARS: usize = 100;

impl fmt::Display for Selection<'_> {
  /// Names the simulated circuit's width and coupling level and both drawn emotes as inline code.
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(
      f,
      "One shot of a simulated {}-qubit spectral Bell circuit ({} step{}) collapsed to `{}`, \
       with `{}` overlaid...",
      self.qubits,
      self.steps.get(),
      if self.steps.get() == 1 { "" } else { "s" },
      Name(&self.base.name),
      Name(&self.overlay.name),
    )
  }
}

/// An emote name without backticks, truncated so it cannot break or flood the inline code span.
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
