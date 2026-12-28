//! `botge-tui` binary entrypoint.

use botge_tui::config::Cli;
use clap::Parser as _;

/// Initializes and runs the `botge-tui` client.
fn main() {
  let _cli = Cli::parse();
}
