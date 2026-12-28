//! `botge-tui` binary entrypoint.

use std::process::ExitCode;

/// Initializes and runs the `botge-tui` client.
fn main() -> ExitCode {
  botge_tui::runtime::run_main()
}
