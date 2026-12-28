//! End-to-end CLI smoke tests exercising the compiled `botge-tui` binary.
#![expect(
  clippy::missing_panics_doc,
  reason = "CLI smoke tests panic on unexpected process status or output"
)]

use std::process::Command;

use tempfile::tempdir;

#[test]
fn cli_supports_help_version_config_logout_and_errors() {
  let bin = env!("CARGO_BIN_EXE_botge-tui");
  let dir = tempdir().ok();
  let Some(temp) = dir else {
    assert!(dir.is_some());
    return;
  };
  let cfg_path = temp.path().join("config.toml");

  let help = Command::new(bin).arg("--help").output().ok();
  assert!(help.as_ref().is_some_and(|out| out.status.success()));

  let version = Command::new(bin).arg("--version").output().ok();
  assert!(version.as_ref().is_some_and(|out| {
    out.status.success() && String::from_utf8_lossy(&out.stdout).contains("botge-tui")
  }));

  let init = Command::new(bin)
    .args([
      "--config",
      &cfg_path.to_string_lossy(),
      "config",
      "init",
      "--api-base-url",
      "https://botge.example.com",
      "--discord-app-id",
      "123456789012345678",
    ])
    .output()
    .ok();
  assert!(init.as_ref().is_some_and(|out| out.status.success()));

  let set = Command::new(bin)
    .args([
      "--config",
      &cfg_path.to_string_lossy(),
      "config",
      "set",
      "graphics",
      "halfblocks",
    ])
    .output()
    .ok();
  assert!(set.as_ref().is_some_and(|out| out.status.success()));

  let show = Command::new(bin)
    .args(["--config", &cfg_path.to_string_lossy(), "config", "show"])
    .output()
    .ok();
  assert!(show.as_ref().is_some_and(|out| {
    out.status.success() && String::from_utf8_lossy(&out.stdout).contains("botge.example.com")
  }));

  let logout = Command::new(bin)
    .args(["--config", &cfg_path.to_string_lossy(), "logout"])
    .output()
    .ok();
  assert!(logout.as_ref().is_some_and(|out| out.status.success()));

  let invalid = Command::new(bin).arg("--no-such-flag").output().ok();
  assert!(invalid.as_ref().is_some_and(|out| !out.status.success()));

  let bad_cfg = Command::new(bin)
    .args([
      "--config",
      &cfg_path.to_string_lossy(),
      "config",
      "set",
      "unknown_key",
      "value",
    ])
    .output()
    .ok();
  assert!(bad_cfg.as_ref().is_some_and(|out| !out.status.success()));
}
