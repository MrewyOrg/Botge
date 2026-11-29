//! Personal quote records, input limits, and failures shared by application and storage.

use std::{fmt, str::FromStr};

/// Maximum number of saved quotes per Discord user.
pub const MAX_QUOTES: usize = 100;
/// Maximum name length in UTF-16 code units, as used by Discord inputs.
pub const MAX_QUOTE_NAME: u16 = 32;
/// Maximum text length in UTF-16 code units, leaving room for a complete Discord message.
pub const MAX_QUOTE_TEXT: u16 = 2000;

/// A trimmed display name with a case-insensitive lookup key.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QuoteName(String);

impl QuoteName {
  /// Returns the author's spelling after trimming outer whitespace.
  #[must_use]
  pub fn as_str(&self) -> &str {
    &self.0
  }

  /// Returns the normalized key for comparisons and stable ordering.
  #[must_use]
  pub fn key(&self) -> String {
    self.0.to_lowercase()
  }
}

impl FromStr for QuoteName {
  type Err = QuoteProblem;

  fn from_str(s: &str) -> Result<Self, Self::Err> {
    let name = s.trim();
    if name.is_empty()
      || name.len() > usize::from(MAX_QUOTE_NAME) * 3
      || name.encode_utf16().count() > usize::from(MAX_QUOTE_NAME)
      || name.chars().any(char::is_control)
    {
      return Err(QuoteProblem::Name);
    }
    Ok(Self(name.to_owned()))
  }
}

/// Message text validated for reposting in one Discord message.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QuoteText(String);

impl QuoteText {
  /// Returns the original message text.
  #[must_use]
  pub fn as_str(&self) -> &str {
    &self.0
  }

  /// Takes ownership of the original message text.
  #[must_use]
  pub fn into_string(self) -> String {
    self.0
  }
}

impl FromStr for QuoteText {
  type Err = QuoteProblem;

  fn from_str(s: &str) -> Result<Self, Self::Err> {
    let text = s;
    if text.len() > usize::from(MAX_QUOTE_TEXT) * 3
      || text.encode_utf16().count() > usize::from(MAX_QUOTE_TEXT)
      || text.trim().is_empty()
    {
      return Err(QuoteProblem::Text);
    }
    Ok(Self(text.to_owned()))
  }
}

/// Identifies a particular version of a quote within its owner's collection.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QuoteVersion {
  /// The quote's display name when this version was read.
  pub name: QuoteName,
  /// The database revision assigned by the last successful save or rename.
  pub revision: u64,
}

/// The saved text and version of a personally owned quote.
#[derive(Debug, Eq, PartialEq)]
pub struct Quote {
  /// Identifies the row for a subsequent rename or deletion.
  pub version: QuoteVersion,
  /// Original Discord message text.
  pub text: QuoteText,
}

/// Expected validation, ownership, and consistency failures for personal quote operations.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum QuoteProblem {
  /// The name is empty, too long, or contains control characters.
  Name,
  /// The text is empty or too long.
  Text,
  /// This owner already uses the normalized name.
  DuplicateName,
  /// This owner already saved the same text.
  DuplicateText,
  /// This owner has reached the quote limit.
  Full,
  /// The requested quote does not exist under this owner.
  Missing,
  /// The selected version has expired, changed, or already been used.
  Stale,
  /// The control was issued to a different Discord user.
  Owner,
  /// The process has reached its capacity for active controls.
  Busy,
  /// The deletion confirmation was missing or incorrect.
  Confirmation,
}

impl fmt::Display for QuoteProblem {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::Name => write!(
        f,
        "Enter a single-line quote name of 1 to {MAX_QUOTE_NAME} characters."
      ),
      Self::Text => write!(
        f,
        "Choose a message with 1 to {MAX_QUOTE_TEXT} characters of text."
      ),
      Self::DuplicateName => f.write_str("You already have a quote with that name."),
      Self::DuplicateText => f.write_str("You already saved this message text."),
      Self::Full => write!(f, "You can save up to {MAX_QUOTES} quotes."),
      Self::Missing => f.write_str("You do not have that saved quote."),
      Self::Stale => {
        f.write_str("This quote control is out of date. Reopen /quote-list or the message action.")
      }
      Self::Owner => f.write_str("This quote control belongs to another user."),
      Self::Busy => f.write_str("Too many quote controls are open. Try again in a few minutes."),
      Self::Confirmation => {
        f.write_str("Enter DELETE to confirm that you want to remove the quote.")
      }
    }
  }
}

impl std::error::Error for QuoteProblem {}

#[cfg(test)]
mod tests;
