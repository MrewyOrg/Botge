//! Exercises redb ownership, ordered reads, atomic writes, and backup compatibility.

use std::{sync::Barrier, thread};

use super::*;

const OWNER: NonZeroU64 = NonZeroU64::MIN;
const OTHER: NonZeroU64 = NonZeroU64::MAX;

/// Inserts one fixture quote through the normal storage API.
///
/// # Errors
///
/// Returns an error if the fixture cannot be saved.
fn save(store: &Store, owner: NonZeroU64, name: &str, text: &str) -> Result<()> {
  store.save_quote(
    owner,
    &QuoteName::from_str(name)?,
    &QuoteText::from_str(text)?,
  )
}

/// Reads the saved revision rather than inferring how it was allocated.
///
/// # Errors
///
/// Returns an error if the fixture is missing or unreadable.
fn version(store: &Store, owner: NonZeroU64, name: &str) -> Result<QuoteVersion> {
  Ok(
    store
      .quote(owner, &QuoteName::from_str(name)?)?
      .context("expected quote")?
      .version,
  )
}

/// Checks the storage denial reason.
///
/// # Panics
///
/// Panics if the operation succeeds or returns a different error.
fn assert_denied<T>(result: Result<T>, reason: QuoteProblem) {
  assert_eq!(
    result.err().and_then(|error| error.downcast().ok()),
    Some(reason)
  );
}

/// Checks owner isolation, order, and revisions before and after reopening redb.
///
/// # Errors
/// Returns any fixture setup or unexpected operation error.
///
/// # Panics
/// Panics if an observed outcome differs from the expected one.
#[test]
fn isolates_owners_and_keeps_normalized_order_across_reopen() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let path = directory.path().join("quotes.redb");
  let store = Store::open(&path)?;
  save(&store, OWNER, " zebra ", " original text ")?;
  save(&store, OWNER, "Alpha", "alpha text")?;
  save(&store, OTHER, "ZEBRA", " original text ")?;
  let before = version(&store, OWNER, "Zebra")?;
  drop(store);
  crate::verify_backup(&path)?;

  let store = Store::open(&path)?;
  let names = store.quotes(OWNER)?;
  let names: Vec<_> = names
    .iter()
    .map(|quote| quote.version.name.as_str())
    .collect();
  assert_eq!(names, ["Alpha", "zebra"]);
  assert_eq!(store.quotes(OTHER)?.len(), 1);
  assert_eq!(
    store.quote_with_text(OWNER, &QuoteText::from_str(" original text ")?)?,
    Some(before.clone())
  );
  let missing = QuoteText::from_str("original text")?;
  assert_eq!(store.quote_with_text(OTHER, &missing)?, None);
  assert!(
    store
      .quote(OTHER, &QuoteName::from_str("alpha")?)?
      .is_none()
  );
  assert_denied(store.delete_quote(OTHER, &before), QuoteProblem::Stale);
  assert_eq!(version(&store, OWNER, "ZeBrA")?, before);
  Ok(())
}

/// Checks that denied writes preserve the stored quotes and their revisions.
///
/// # Errors
/// Returns any fixture setup or unexpected operation error.
///
/// # Panics
/// Panics if an observed outcome differs from the expected one.
#[test]
fn denies_duplicates_collisions_and_stale_changes_atomically() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let store = Store::open(&directory.path().join("quotes.redb"))?;
  save(&store, OWNER, "Écho", "one")?;
  save(&store, OWNER, "Collision", "two")?;
  assert_denied(
    save(&store, OWNER, " éCHO ", "three"),
    QuoteProblem::DuplicateName,
  );
  assert_denied(
    save(&store, OWNER, "Fresh", "one"),
    QuoteProblem::DuplicateText,
  );

  let echo = version(&store, OWNER, "écho")?;
  let collision = QuoteName::from_str(" COLLISION ")?;
  assert_denied(
    store.rename_quote(OWNER, &echo, &collision),
    QuoteProblem::DuplicateName,
  );
  assert_eq!(version(&store, OWNER, "écho")?, echo);
  store.rename_quote(OWNER, &echo, &QuoteName::from_str("ÉCHO")?)?;
  let upper = version(&store, OWNER, "écho")?;
  assert_eq!(upper.name.as_str(), "ÉCHO");
  assert_denied(store.delete_quote(OWNER, &echo), QuoteProblem::Stale);
  assert_denied(
    store.rename_quote(OWNER, &echo, &QuoteName::from_str("New")?),
    QuoteProblem::Stale,
  );
  store.rename_quote(OWNER, &upper, &QuoteName::from_str("Other")?)?;
  assert_denied(store.delete_quote(OWNER, &upper), QuoteProblem::Missing);
  assert_denied(
    store.rename_quote(OWNER, &upper, &collision),
    QuoteProblem::Missing,
  );
  let other = version(&store, OWNER, "Other")?;
  store.delete_quote(OWNER, &other)?;
  assert_denied(store.delete_quote(OWNER, &other), QuoteProblem::Missing);
  save(&store, OWNER, "Other", "one")?;
  assert_denied(store.delete_quote(OWNER, &other), QuoteProblem::Stale);
  assert_eq!(store.quotes(OWNER)?.len(), 2);
  Ok(())
}

/// Fills one collection, then checks owner isolation and freed capacity.
///
/// # Errors
/// Returns any fixture setup or unexpected operation error.
///
/// # Panics
/// Panics if an observed outcome differs from the expected one.
#[test]
fn enforces_the_limit_for_each_owner() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let store = Store::open(&directory.path().join("quotes.redb"))?;
  for index in 0..MAX_QUOTES {
    let text = format!("Quote {index}");
    save(&store, OWNER, &text, &text)?;
  }
  assert_denied(
    save(&store, OWNER, "One more", "One more"),
    QuoteProblem::Full,
  );
  save(&store, OTHER, "One more", "One more")?;
  let selected = version(&store, OWNER, "Quote 0")?;
  store.delete_quote(OWNER, &selected)?;
  save(&store, OWNER, "One more", "One more")?;
  assert_eq!(store.quotes(OWNER)?.len(), MAX_QUOTES);
  Ok(())
}

/// Races save, rename, and delete against the same names and revision.
///
/// # Errors
/// Returns any fixture setup or unexpected operation error.
///
/// # Panics
/// Panics if an observed outcome differs from the expected one.
#[test]
fn concurrent_save_rename_and_delete_commit_consistent_versions() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let store = Store::open(&directory.path().join("quotes.redb"))?;
  save(&store, OWNER, "old", "original")?;
  let old = version(&store, OWNER, "old")?;
  let new = QuoteName::from_str("new")?;
  let ready = Barrier::new(3);
  let (save_result, rename_result, delete_result) = thread::scope(|scope| -> Result<_> {
    let saving = scope.spawn(|| {
      ready.wait();
      save(&store, OWNER, "NEW", "new text")
    });
    let renaming = scope.spawn(|| {
      ready.wait();
      store.rename_quote(OWNER, &old, &new)
    });
    let deleting = scope.spawn(|| {
      ready.wait();
      store.delete_quote(OWNER, &old)
    });
    Ok((
      saving.join().ok().context("save worker panicked")?,
      renaming.join().ok().context("rename worker panicked")?,
      deleting.join().ok().context("delete worker panicked")?,
    ))
  })?;
  assert_ne!(rename_result.is_ok(), delete_result.is_ok());
  assert_ne!(rename_result.is_ok(), save_result.is_ok());
  let quotes = store.quotes(OWNER)?;
  assert_eq!(quotes.len(), 1);
  let quote = quotes.first().context("expected a surviving quote")?;
  assert_eq!(quote.version.name.key(), "new");
  assert_eq!(
    quote.text.as_str(),
    if rename_result.is_ok() {
      "original"
    } else {
      "new text"
    }
  );
  Ok(())
}

/// Checks backup verification for absent, corrupt, and mismatched quote tables.
///
/// # Errors
/// Returns any fixture setup or unexpected operation error.
///
/// # Panics
/// Panics if an observed outcome differs from the expected one.
#[test]
fn verifies_pre_quote_backups_and_rejects_invalid_quote_rows() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let path = directory.path().join("quotes.redb");
  let store = Store::open(&path)?;
  let transaction = store.0.begin_write()?;
  assert!(transaction.delete_table(QUOTES)?);
  assert!(transaction.delete_table(META)?);
  transaction.commit()?;
  drop(store);
  crate::verify_backup(&path)?;

  for (key, value) in [
    ("wrong-key", ("name", "text", 1)),
    ("empty-text", ("empty-text", "", 1)),
  ] {
    let store = Store::open(&path)?;
    let transaction = store.0.begin_write()?;
    drop(
      transaction
        .open_table(QUOTES)?
        .insert((OWNER, key), value)?,
    );
    transaction.commit()?;
    assert_eq!(store.quotes(OWNER).is_ok(), key == "wrong-key");
    drop(store);
    let error = crate::verify_backup(&path)
      .err()
      .context("expected invalid backup")?;
    assert_eq!(error.to_string(), "could not verify personal quotes");
    let store = Store::open(&path)?;
    let transaction = store.0.begin_write()?;
    drop(transaction.open_table(QUOTES)?.remove((OWNER, key))?);
    transaction.commit()?;
  }
  let store = Store::open(&path)?;
  let transaction = store.0.begin_write()?;
  assert!(transaction.delete_table(QUOTES)?);
  let wrong = TableDefinition::<u64, u64>::new(QUOTES.name());
  drop(transaction.open_table(wrong)?);
  transaction.commit()?;
  drop(store);
  assert!(crate::verify_backup(&path).err().is_some());
  assert!(Store::open(&path).err().is_some());
  Ok(())
}

/// Rejects missing quote tables and impossible revisions in databases that saved quotes.
///
/// # Errors
///
/// Returns any fixture setup or unexpected operation error.
///
/// # Panics
///
/// Panics if an invalid revision or missing table passes verification.
#[test]
fn verifies_quote_revision_history_and_refuses_to_recreate_a_missing_table() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let path = directory.path().join("quotes.redb");
  for (record_revision, last_revision) in [(1, None), (2, Some(1)), (0, Some(1))] {
    let store = Store::open(&path)?;
    let transaction = store.0.begin_write()?;
    drop(
      transaction
        .open_table(QUOTES)?
        .insert((OWNER, "saved"), ("Saved", "text", record_revision))?,
    );
    if let Some(last) = last_revision {
      drop(transaction.open_table(META)?.insert(REVISION, last)?);
    }
    transaction.commit()?;
    drop(store);
    let error = crate::verify_backup(&path)
      .err()
      .context("expected invalid quote revision")?;
    assert_eq!(
      error.root_cause().to_string(),
      "Invalid personal quote revision"
    );
  }

  let store = Store::open(&path)?;
  let transaction = store.0.begin_write()?;
  assert!(transaction.delete_table(QUOTES)?);
  transaction.commit()?;
  drop(store);
  let error = crate::verify_backup(&path)
    .err()
    .context("expected missing quote table")?;
  assert_eq!(error.to_string(), "could not verify personal quotes");
  let error = Store::open(&path)
    .err()
    .context("expected database open to fail")?;
  assert!(
    error
      .to_string()
      .contains("personal quote table is missing")
  );
  Ok(())
}

/// Forces the sequence limit and checks that the old record survives.
///
/// # Errors
/// Returns any fixture setup or unexpected operation error.
///
/// # Panics
/// Panics if an observed outcome differs from the expected one.
#[test]
fn revision_overflow_rolls_back_without_replacing_the_quote() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let store = Store::open(&directory.path().join("quotes.redb"))?;
  save(&store, OWNER, "old", "original")?;
  let old = version(&store, OWNER, "old")?;
  let transaction = store.0.begin_write()?;
  drop(transaction.open_table(META)?.insert(REVISION, u64::MAX)?);
  transaction.commit()?;
  let error = store
    .rename_quote(OWNER, &old, &QuoteName::from_str("new")?)
    .err()
    .context("expected exhausted revisions")?;
  assert_eq!(error.to_string(), "Quote revision limit reached");
  assert_eq!(version(&store, OWNER, "old")?, old);
  Ok(())
}
