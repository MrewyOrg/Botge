//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use anyhow::Result;

use super::{
  CommandRunner as _, CommandSpec, SysEnv as _, SystemEnv, SystemRunner, parse_os_release,
  parse_proc_status_uid,
};
use crate::compose::tests::assert_err_contains;

#[test]
fn parse_os_release_validates_supported_distros() -> Result<()> {
  let debian12 = "ID=debian\nVERSION_ID=\"12\"\nVERSION_CODENAME=bookworm\n";
  assert!(parse_os_release(debian12)?.is_supported());

  let debian13 = "ID=debian\nVERSION_ID=\"13\"\nVERSION_CODENAME=trixie\n";
  let parsed = parse_os_release(debian13)?;
  assert!(parsed.is_supported());
  assert_eq!(parsed.version_codename, "trixie");

  let ubuntu24 = "# comment\n\nID=ubuntu\nVERSION_ID=\"24.04\"\nVERSION_CODENAME='noble'\n";
  assert!(parse_os_release(ubuntu24)?.is_supported());

  let alpine =
    "NO_EQUALS\nPRETTY_NAME=\"Alpine\"\nID=alpine\nVERSION_ID=3.20\nVERSION_CODENAME=edge\n";
  assert!(!parse_os_release(alpine)?.is_supported());

  assert_err_contains(
    parse_os_release("ID=debian\nVERSION_ID=13\n"),
    "VERSION_CODENAME",
  );
  assert_err_contains(
    parse_os_release("ID=\nVERSION_ID=13\nVERSION_CODENAME=trixie\n"),
    "ID",
  );
  assert_err_contains(
    parse_os_release("ID=debian\nVERSION_ID=\nVERSION_CODENAME=trixie\n"),
    "VERSION_ID",
  );
  assert_err_contains(
    parse_os_release("ID=debian\nVERSION_CODENAME=trixie\n"),
    "VERSION_ID",
  );
  assert_err_contains(
    parse_os_release("VERSION_ID=13\nVERSION_CODENAME=trixie\n"),
    "ID",
  );
  Ok(())
}

#[test]
fn parse_proc_status_uid_reads_effective_uid() -> Result<()> {
  let status = "Name:\tbotge-control\nUid:\t1000\t0\t0\t0\nGid:\t1000\t1000\t1000\t1000\n";
  assert_eq!(parse_proc_status_uid(status)?, 0);
  assert_err_contains(parse_proc_status_uid("Name:\tx\n"), "/proc/self/status");
  assert_err_contains(parse_proc_status_uid("Uid:\t1000\n"), "/proc/self/status");
  assert_err_contains(
    parse_proc_status_uid("Uid:\t1000\tabc\n"),
    "/proc/self/status",
  );
  Ok(())
}

#[tokio::test]
async fn system_runner_and_env_execute_basic_queries() -> Result<()> {
  let spec = CommandSpec::new("sh")
    .args(["-c", "printf '%s' \"$TEST_VAL\""])
    .cwd("/tmp")
    .env("TEST_VAL", "ok");
  let output = SystemRunner.run(&spec).await?;
  assert!(output.is_success());
  assert_eq!(output.stdout, "ok");

  let plain = CommandSpec::new("false");
  let failed = SystemRunner.run(&plain).await?;
  assert!(!failed.is_success());

  let missing = CommandSpec::new("/nonexistent-botge-control-binary");
  assert_err_contains(SystemRunner.run(&missing).await, "nonexistent");

  let env = SystemEnv;
  let uid = env.effective_uid().await?;
  assert!(uid < u32::MAX);
  assert!(env.now_unix() > 0);
  let _os_release = env.os_release().await;

  let dir = tempfile::tempdir()?;
  let os_file = dir.path().join("os-release");
  std::fs::write(
    &os_file,
    "ID=debian\nVERSION_ID=\"13\"\nVERSION_CODENAME=trixie\n",
  )?;
  assert!(super::read_os_release_from(&os_file)?.is_supported());
  assert_err_contains(
    super::read_os_release_from(&dir.path().join("missing")),
    "os-release",
  );
  Ok(())
}
