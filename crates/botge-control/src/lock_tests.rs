//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use std::{assert_matches, path::Path};

use anyhow::Result;
use tempfile::tempdir;

use super::{ControlLock, LockMode, LockOutcome};
use crate::compose::tests::assert_err_contains;

#[test]
fn shared_and_exclusive_lock_semantics_hold() -> Result<()> {
  let dir = tempdir()?;
  let lock_path = dir.path().join("sub").join("control.lock");

  let shared_one = ControlLock::try_acquire(&lock_path, LockMode::Shared)?;
  assert_matches!(shared_one, LockOutcome::Acquired(_));

  let shared_two = ControlLock::try_acquire(&lock_path, LockMode::Shared)?;
  assert_matches!(shared_two, LockOutcome::Acquired(_));

  let excl_while_shared = ControlLock::try_acquire(&lock_path, LockMode::Exclusive)?;
  assert_matches!(excl_while_shared, LockOutcome::Busy);

  drop(shared_one);
  assert_matches!(
    ControlLock::try_acquire(&lock_path, LockMode::Exclusive)?,
    LockOutcome::Busy
  );
  drop(shared_two);

  let excl = ControlLock::try_acquire(&lock_path, LockMode::Exclusive)?;
  assert_matches!(excl, LockOutcome::Acquired(_));

  let shared_while_excl = ControlLock::try_acquire(&lock_path, LockMode::Shared)?;
  assert_matches!(shared_while_excl, LockOutcome::Busy);

  let excl_while_excl = ControlLock::try_acquire(&lock_path, LockMode::Exclusive)?;
  assert_matches!(excl_while_excl, LockOutcome::Busy);

  drop(excl);
  let reacquired = ControlLock::try_acquire(&lock_path, LockMode::Exclusive)?;
  assert_matches!(reacquired, LockOutcome::Acquired(_));
  assert_ne!(format!("{reacquired:?}"), "");

  let temp_file = tempfile::tempfile()?;
  assert_err_contains(
    super::map_try_lock_outcome(
      Err(std::fs::TryLockError::Error(std::io::Error::other("io"))),
      temp_file,
    ),
    "advisory lock",
  );

  let symlink_target = dir.path().join("target.lock");
  std::fs::write(&symlink_target, b"")?;
  let symlink_lock = dir.path().join("sym.lock");
  std::os::unix::fs::symlink(&symlink_target, &symlink_lock)?;
  assert_err_contains(
    ControlLock::try_acquire(&symlink_lock, LockMode::Exclusive),
    "open lock file",
  );

  let dir_lock = dir.path().join("dir.lock");
  std::fs::create_dir_all(&dir_lock)?;
  assert_err_contains(
    ControlLock::try_acquire(&dir_lock, LockMode::Exclusive),
    "open lock file",
  );
  assert_ne!(format!("{:?}", LockMode::Shared), "");

  // Passing an existing directory, a path under a regular file, or an empty path triggers an error.
  let regular_file = dir.path().join("regular");
  std::fs::write(&regular_file, b"x")?;
  assert_err_contains(
    ControlLock::try_acquire(&regular_file.join("lock"), LockMode::Exclusive),
    "lock directory",
  );
  assert_err_contains(
    ControlLock::try_acquire(dir.path(), LockMode::Exclusive),
    "open lock file",
  );
  assert_err_contains(
    ControlLock::try_acquire(Path::new(""), LockMode::Exclusive),
    "parent directory",
  );
  assert_err_contains(
    ControlLock::try_acquire(Path::new("/dev/null"), LockMode::Exclusive),
    "regular file",
  );
  Ok(())
}
