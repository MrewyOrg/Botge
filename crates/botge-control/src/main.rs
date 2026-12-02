//! `botge-control` CLI binary entrypoint.

use std::io;

use anyhow::Result;
use botge_control::{
  admin::{HostPaths, update::HttpReleaseFetcher},
  app,
  cli::Cli,
  runner::{SystemEnv, SystemRunner},
};
use clap::Parser as _;

/// Initializes logging, parses CLI arguments, and runs the requested control command.
///
/// # Errors
///
/// Returns an error if CLI execution fails.
///
/// # Panics
///
/// Panics if the Tokio multi-threaded runtime cannot be initialized.
#[tokio::main]
async fn main() -> Result<()> {
  tracing_subscriber::fmt()
    .with_writer(io::stderr)
    .with_target(false)
    .init();

  let cli = Cli::parse();
  app::dispatch(
    &cli,
    &HostPaths::system(),
    &SystemRunner,
    &SystemEnv,
    &HttpReleaseFetcher::default(),
  )
  .await
}
