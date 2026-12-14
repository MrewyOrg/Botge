//! Non-blocking shared and exclusive advisory file locks (`flock`).

use std::{
  fs::{self, File, OpenOptions, TryLockError},
  os::unix::fs::OpenOptionsExt as _,
  path::Path,
};

use anyhow::{Context as _, Result, ensure};

/// Lock acquisition mode for control operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LockMode {
  /// Shared lock for concurrent read-only operations (`status`, `logs`).
  Shared,
  /// Exclusive lock for mutating operations (`up`, `stop`, `deploy`, `rollback`, `prune`, `backup`).
  Exclusive,
}

/// Result of a non-blocking lock attempt.
#[derive(Debug)]
pub enum LockOutcome {
  /// Lock was acquired and is held until the [`ControlLock`] is dropped.
  Acquired(ControlLock),
  /// Another incompatible operation currently holds the lock.
  Busy,
}

/// RAII guard holding an open advisory lock on the control lock file.
#[derive(Debug)]
pub struct ControlLock {
  /// Underlying file descriptor holding the advisory lock until dropped.
  file: File,
}

impl Drop for ControlLock {
  /// Explicitly unlocks the file descriptor so child FDs across fork/exec cannot pin the lock.
  fn drop(&mut self) {
    drop(self.file.unlock());
  }
}

impl ControlLock {
  /// Attempts to acquire an advisory lock at `path` without blocking.
  ///
  /// # Errors
  ///
  /// Returns an error if the parent directory or lock file cannot be opened, or if locking fails
  /// with an unexpected OS error.
  pub fn try_acquire(path: &Path, mode: LockMode) -> Result<LockOutcome> {
    let parent = path
      .parent()
      .context("Lock path must have a parent directory.")?;
    fs::create_dir_all(parent).context("Failed to create lock directory.")?;
    let file = OpenOptions::new()
      .create(true)
      .read(true)
      .write(true)
      .truncate(false)
      .mode(0o600)
      .custom_flags(libc::O_NOFOLLOW)
      .open(path)
      .context("Failed to open lock file.")?;
    ensure!(
      file.metadata()?.is_file(),
      "Lock path must be a regular file."
    );

    let attempt = match mode {
      LockMode::Shared => file.try_lock_shared(),
      LockMode::Exclusive => file.try_lock(),
    };
    map_try_lock_outcome(attempt, file)
  }
}

/// Maps a [`TryLockError`] result from `try_lock` / `try_lock_shared` into [`LockOutcome`].
///
/// # Errors
///
/// Returns an error if locking failed with an OS error other than `WouldBlock`.
fn map_try_lock_outcome(
  attempt: std::result::Result<(), TryLockError>,
  file: File,
) -> Result<LockOutcome> {
  match attempt {
    Ok(()) => Ok(LockOutcome::Acquired(ControlLock { file })),
    Err(TryLockError::WouldBlock) => Ok(LockOutcome::Busy),
    Err(TryLockError::Error(err)) => Err(err).context("Failed to acquire advisory lock."),
  }
}

#[cfg(test)]
#[path = "lock_tests.rs"]
mod tests;
