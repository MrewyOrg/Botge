//! Integration smoke tests for the `botge-control` binary entrypoint.

#![expect(
  clippy::missing_panics_doc,
  reason = "Integration test uses assertions"
)]

use std::process::Command;

#[test]
fn binary_reports_help_version_and_socket_error() {
  let bin = env!("CARGO_BIN_EXE_botge-control");

  let version = Command::new(bin).arg("--version").output();
  assert!(version.as_ref().is_ok_and(|out| out.status.success()));

  let help = Command::new(bin).arg("--help").output();
  assert!(help.as_ref().is_ok_and(|out| out.status.success()));

  let bad = Command::new(bin).arg("--unknown-flag").output();
  assert!(bad.as_ref().is_ok_and(|out| !out.status.success()));

  let missing_sock = Command::new(bin)
    .args(["--socket", "/tmp/botge-control-nonexistent.sock", "status"])
    .output();
  assert!(missing_sock.as_ref().is_ok_and(|out| !out.status.success()));
}
