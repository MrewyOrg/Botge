//! Exercises validation for names and full-message text at Discord's length boundaries.

use super::*;

/// Checks the display spelling and accepted Unicode length boundary.
///
/// # Errors
/// Returns a validation error for rejected fixture input.
///
/// # Panics
/// Panics if a valid name is changed incorrectly.
#[test]
fn normalizes_valid_names_without_changing_the_display_spelling() -> Result<(), QuoteProblem> {
  let name = QuoteName::from_str("  Écho Name  ")?;
  assert_eq!(name.as_str(), "Écho Name");
  assert_eq!(name.key(), "écho name");
  let boundary = "🪿".repeat(16);
  assert_eq!(QuoteName::from_str(&boundary)?.as_str(), boundary);
  Ok(())
}

/// Checks invalid names at each validation boundary.
///
/// # Panics
/// Panics if an invalid name is accepted.
#[test]
fn rejects_empty_long_and_multiline_names() {
  for bad in [
    " \t".to_owned(),
    "a\nb".to_owned(),
    "🪿".repeat(17),
    "🌎".repeat(33),
  ] {
    assert_eq!(QuoteName::from_str(bad.as_str()), Err(QuoteProblem::Name));
  }
}

/// Checks exact message text preservation and the accepted Unicode length boundary.
///
/// # Errors
/// Returns a validation error for rejected fixture input.
///
/// # Panics
/// Panics if text is changed or invalid text is accepted.
#[test]
fn preserves_original_text_and_rejects_unpostable_messages() -> Result<(), QuoteProblem> {
  let raw = " Hello, @everyone!\n🪿 ";
  let text = QuoteText::from_str(raw)?;
  assert_eq!(text.as_str(), raw);
  assert_eq!(text.into_string(), raw);
  let boundary = "🪿".repeat(1000);
  assert_eq!(QuoteText::from_str(&boundary)?.as_str(), boundary);
  for bad in ["\n  ".to_owned(), "🪿".repeat(1001), "🌎".repeat(2001)] {
    assert_eq!(QuoteText::from_str(bad.as_str()), Err(QuoteProblem::Text));
  }
  Ok(())
}

/// Checks the user-facing reason given for each expected failure.
///
/// # Panics
/// Panics if an error message omits its expected detail.
#[test]
fn explains_denied_quote_requests() {
  for (problem, detail) in [
    (QuoteProblem::Name, "name"),
    (QuoteProblem::Text, "message"),
    (QuoteProblem::DuplicateName, "already have"),
    (QuoteProblem::DuplicateText, "already saved"),
    (QuoteProblem::Full, "up to 100"),
    (QuoteProblem::Missing, "do not have"),
    (QuoteProblem::Stale, "out of date"),
    (QuoteProblem::Owner, "another user"),
    (QuoteProblem::Busy, "Too many"),
    (QuoteProblem::Confirmation, "DELETE"),
  ] {
    assert!(problem.to_string().contains(detail), "{problem}");
  }
}
