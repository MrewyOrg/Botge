//! Error types returned by the bounded `BotgeLang` compiler wrapper.

use std::fmt;

use crate::plan::Diagnostic;

/// Errors returned when invoking or decoding the `botge_lang` Lean binary.
#[derive(Debug)]
pub enum LangError {
  /// The Lean compiler rejected the user expression with a structured diagnostic.
  Compile(Diagnostic),
  /// The raw source string exceeded [`crate::MAX_SOURCE_BYTES`].
  SourceTooLarge,
  /// The `botge_lang` binary path is not configured or missing on disk.
  BinaryNotFound(String),
  /// The compiler process exceeded its wall-clock deadline.
  Timeout,
  /// The compiler output exceeded [`crate::MAX_STDOUT_BYTES`].
  OutputTooLarge,
  /// Spawning or executing the compiler failed unexpectedly.
  ProcessFailed(String),
  /// Compiler stdout could not be parsed as a valid response JSON payload.
  InvalidOutput(String),
}

impl fmt::Display for LangError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::Compile(diag) => write!(f, "{} ({})", diag.message, diag.code),
      Self::SourceTooLarge => write!(f, "BotgeLang expression exceeds maximum byte length."),
      Self::BinaryNotFound(path) => write!(f, "BotgeLang compiler binary not found at {path}."),
      Self::Timeout => write!(f, "BotgeLang compiler timed out."),
      Self::OutputTooLarge => write!(f, "BotgeLang compiler output exceeded byte budget."),
      Self::ProcessFailed(detail) => write!(f, "BotgeLang compiler process failed: {detail}."),
      Self::InvalidOutput(detail) => {
        write!(f, "BotgeLang compiler returned invalid JSON: {detail}.")
      }
    }
  }
}

impl std::error::Error for LangError {}
