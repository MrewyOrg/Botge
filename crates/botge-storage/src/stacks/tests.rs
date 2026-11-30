//! Exercises stack transactions, scope boundaries, and additive backup verification.

use std::{sync::Barrier, thread};

use botge_domain::stacks::{Placement, StackFit, StackLayer};

use super::*;

const MEMBER: StackScope = StackScope {
  guild: NonZeroU64::MIN,
  owner: NonZeroU64::MIN,
};
const LAST_OWNER: StackScope = StackScope {
  owner: NonZeroU64::MAX,
  ..MEMBER
};
const OTHER_GUILD: StackScope = StackScope {
  guild: NonZeroU64::MIN.saturating_add(1),
  ..MEMBER
};
const LAST_SCOPE: StackScope = StackScope {
  guild: NonZeroU64::MAX,
  owner: NonZeroU64::MAX,
};

/// Builds a one-layer recipe using the selected scale.
///
/// # Errors
///
/// Returns an unexpected fixture or operation error.
fn recipe(scale: u16) -> Result<StackRecipe> {
  Ok(StackRecipe::new(
    vec![StackLayer {
      id: "0123456789abcdef01234567".into(),
      placement: Placement::Base,
    }],
    scale,
    StackFit::Natural,
  )?)
}

/// Saves one fixture in the specified library.
///
/// # Errors
///
/// Returns an unexpected fixture or operation error.
fn save(store: &Store, scope: StackScope, name: &str) -> Result<StackVersion> {
  store.save_stack(scope, None, &name.parse()?, &recipe(2)?)
}

/// Compares a denied operation with the expected stack problem.
///
/// # Panics
///
/// Panics if an observed outcome differs from the expected behavior.
fn denied<T>(result: Result<T>, problem: StackProblem) {
  assert_eq!(
    result.err().and_then(|error| error.downcast().ok()),
    Some(problem)
  );
}

/// Checks ownership, name order, and revisions after reopening the database.
///
/// # Errors
///
/// Returns an unexpected fixture or operation error.
///
/// # Panics
///
/// Panics if an observed outcome differs from the expected behavior.
#[test]
fn scopes_reads_and_keeps_sort_order_after_reopen() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let path = dir.path().join("stacks.redb");
  let store = Store::open(&path)?;
  save(&store, MEMBER, "Zebra")?;
  let alpha = save(&store, MEMBER, "Alpha")?;
  save(&store, LAST_OWNER, "Alpha")?;
  save(&store, OTHER_GUILD, "Alpha")?;
  save(&store, LAST_SCOPE, "Alpha")?;
  drop(store);
  crate::verify_backup(&path)?;

  let store = Store::open(&path)?;
  let read = store.stacks(MEMBER)?;
  assert_eq!(
    read
      .iter()
      .map(|item| item.version.name.as_str())
      .collect::<Vec<_>>(),
    ["Alpha", "Zebra",]
  );
  assert_eq!(
    store
      .stack(MEMBER, &"ALPHA".parse()?)?
      .context("expected stack")?
      .version,
    alpha
  );
  for scope in [LAST_OWNER, OTHER_GUILD, LAST_SCOPE] {
    assert_eq!(store.stacks(scope)?.len(), 1);
    denied(store.delete_stack(scope, &alpha), StackProblem::Stale);
  }
  Ok(())
}

/// Checks rename collisions and stale revision rejection within write transactions.
///
/// # Errors
///
/// Returns an unexpected fixture or operation error.
///
/// # Panics
///
/// Panics if an observed outcome differs from the expected behavior.
#[test]
fn updates_and_renames_atomically_using_expected_revisions() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let store = Store::open(&dir.path().join("stacks.redb"))?;
  let first = save(&store, MEMBER, "First")?;
  save(&store, MEMBER, "Taken")?;
  let newer_recipe = recipe(4)?;
  denied(save(&store, MEMBER, "FIRST"), StackProblem::DuplicateName);
  denied(
    store.save_stack(MEMBER, Some(&first), &"TAKEN".parse()?, &newer_recipe),
    StackProblem::DuplicateName,
  );
  assert_eq!(
    store
      .stack(MEMBER, &first.name)?
      .context("original")?
      .recipe,
    recipe(2)?
  );

  let updated = store.save_stack(MEMBER, Some(&first), &"first".parse()?, &newer_recipe)?;
  denied(store.delete_stack(MEMBER, &first), StackProblem::Stale);
  let renamed = store.save_stack(MEMBER, Some(&updated), &"Renamed".parse()?, &newer_recipe)?;
  assert!(renamed.revision > updated.revision);
  assert!(store.stack(MEMBER, &first.name)?.is_none());
  assert_eq!(
    store
      .stack(MEMBER, &renamed.name)?
      .context("new name")?
      .recipe,
    newer_recipe
  );
  denied(store.delete_stack(MEMBER, &updated), StackProblem::Stale);
  store.delete_stack(MEMBER, &renamed)?;
  let recreated = save(&store, MEMBER, "Renamed")?;
  assert!(recreated.revision > renamed.revision);
  denied(store.delete_stack(MEMBER, &renamed), StackProblem::Stale);
  Ok(())
}

/// Runs two simultaneous writes with a single free slot.
///
/// # Errors
///
/// Returns an unexpected fixture or operation error.
///
/// # Panics
///
/// Panics if an observed outcome differs from the expected behavior.
#[test]
fn concurrent_saves_can_only_take_one_last_slot() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let store = Store::open(&dir.path().join("stacks.redb"))?;
  for index in 1..MAX_STACKS {
    save(&store, MEMBER, &format!("Stack {index}"))?;
  }
  let barrier = Barrier::new(2);
  let (a, b) = thread::scope(|scope| {
    let a = scope.spawn(|| {
      barrier.wait();
      save(&store, MEMBER, "Final A")
    });
    let b = scope.spawn(|| {
      barrier.wait();
      save(&store, MEMBER, "Final B")
    });
    (a.join(), b.join())
  });
  let a = a.map_err(|_panic| anyhow::anyhow!("first writer panicked"))?;
  let b = b.map_err(|_panic| anyhow::anyhow!("second writer panicked"))?;
  assert_ne!(a.is_ok(), b.is_ok());
  denied(a.and(b), StackProblem::Full);
  assert_eq!(store.stacks(MEMBER)?.len(), MAX_STACKS);
  save(&store, OTHER_GUILD, "Independent capacity")?;
  Ok(())
}

/// Checks missing-table handling before and after stack history exists.
///
/// # Errors
///
/// Returns an unexpected fixture or operation error.
///
/// # Panics
///
/// Panics if an observed outcome differs from the expected behavior.
#[test]
fn accepts_old_backup_and_requires_the_table_after_first_save() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let path = dir.path().join("stacks.redb");
  let store = Store::open(&path)?;
  let transaction = store.0.begin_write()?;
  assert!(transaction.delete_table(STACKS)?);
  transaction.commit()?;
  drop(store);
  crate::verify_backup(&path)?;

  let store = Store::open(&path)?;
  let saved = save(&store, MEMBER, "Stack")?;
  store.delete_stack(MEMBER, &saved)?;
  let transaction = store.0.begin_write()?;
  assert!(transaction.delete_table(STACKS)?);
  transaction.commit()?;
  drop(store);
  let error = crate::verify_backup(&path)
    .err()
    .context("expected missing table error")?;
  assert!(error.to_string().contains("saved emote stacks"));
  let error = Store::open(&path).err().context("expected startup error")?;
  assert!(error.to_string().contains("stack history"));
  Ok(())
}

/// Checks backup validation for malformed rows and invalid revisions.
///
/// # Errors
///
/// Returns an unexpected fixture or operation error.
///
/// # Panics
///
/// Panics if an observed outcome differs from the expected behavior.
#[test]
fn backup_verification_checks_the_recipe_key_and_revision() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let encoded = serde_json::to_string(&recipe(2)?)?;
  for (label, name, contents, revision) in [
    ("bad-key", "Other", encoded.as_str(), 1),
    ("bad-json", "Stack", "{}", 1),
    ("ahead", "Stack", encoded.as_str(), 2),
    ("zero", "Stack", encoded.as_str(), 0),
  ] {
    let path = dir.path().join(label);
    let store = Store::open(&path)?;
    save(&store, MEMBER, "Stack")?;
    let transaction = store.0.begin_write()?;
    {
      let mut table = transaction.open_table(STACKS)?;
      drop(table.insert(key(MEMBER, "stack"), (name, contents, revision))?)
    };
    transaction.commit()?;
    drop(store);
    let error = crate::verify_backup(&path)
      .err()
      .with_context(|| format!("accepted {label}"))?;
    assert!(error.to_string().contains("saved emote stacks"));
  }
  Ok(())
}

/// Rejects an ahead-of-counter revision during reads and before mutations.
///
/// # Errors
///
/// Returns an unexpected fixture or operation error.
///
/// # Panics
///
/// Panics if a corrupt row is accessible or changes the next revision.
#[test]
fn a_corrupt_revision_is_never_exposed_or_reallocated_by_an_edit() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let store = Store::open(&dir.path().join("stacks.redb"))?;
  let mut version = save(&store, MEMBER, "Stack")?;
  version.revision = version
    .revision
    .checked_add(1)
    .context("fixture revision")?;
  let transaction = store.0.begin_write()?;
  {
    let mut table = transaction.open_table(STACKS)?;
    let encoded = serde_json::to_string(&recipe(2)?)?;
    drop(table.insert(
      key(MEMBER, "stack"),
      ("Stack", encoded.as_str(), version.revision.get()),
    )?)
  };
  transaction.commit()?;

  for error in [
    store.stack(MEMBER, &version.name).err(),
    store.stacks(MEMBER).err(),
    store
      .save_stack(MEMBER, Some(&version), &version.name, &recipe(3)?)
      .err(),
    store.delete_stack(MEMBER, &version).err(),
  ] {
    assert_eq!(
      error.context("accepted a corrupt revision")?.to_string(),
      "Invalid saved stack revision"
    );
  }
  let transaction = store.0.begin_read()?;
  assert_eq!(
    last_revision(&transaction.open_table(META)?)?,
    Some(NonZeroU64::MIN)
  );
  Ok(())
}

/// Rejects excess libraries, oversized recipes, and unparsable names from raw rows.
///
/// # Errors
///
/// Returns an unexpected fixture or operation error.
///
/// # Panics
///
/// Panics if a corrupt row is accepted.
#[test]
fn rejects_excess_rows_oversized_recipes_and_bad_names() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let encoded = serde_json::to_string(&recipe(2)?)?;
  let oversized = format!("{encoded:<width$}", width = MAX_RECIPE_BYTES + 1);
  for (label, name, contents) in [
    ("oversized", "Stack", oversized.as_str()),
    ("bad-name", "Bad/Name", encoded.as_str()),
    ("other-key", "Other", encoded.as_str()),
    ("untrimmed", " Stack", encoded.as_str()),
  ] {
    let path = dir.path().join(label);
    let store = Store::open(&path)?;
    save(&store, MEMBER, "Stack")?;
    let transaction = store.0.begin_write()?;
    {
      let mut table = transaction.open_table(STACKS)?;
      drop(table.insert(key(MEMBER, "stack"), (name, contents, 1))?)
    };
    transaction.commit()?;
    assert!(store.stack(MEMBER, &"Stack".parse()?).err().is_some());
    assert!(store.stacks(MEMBER).err().is_some());
    drop(store);
    assert!(
      crate::verify_backup(&path).err().is_some(),
      "accepted {label}"
    );
  }

  let path = dir.path().join("excess");
  let store = Store::open(&path)?;
  save(&store, MEMBER, "Stack")?;
  let transaction = store.0.begin_write()?;
  {
    let mut table = transaction.open_table(STACKS)?;
    for index in 0..MAX_STACKS {
      let name = format!("Extra {index}");
      let name_key = name.to_lowercase();
      drop(table.insert(key(MEMBER, &name_key), (name.as_str(), encoded.as_str(), 1))?);
    }
  };
  transaction.commit()?;
  assert_eq!(
    store
      .stacks(MEMBER)
      .err()
      .context("listed an excess library")?
      .to_string(),
    "Saved stack library exceeds capacity"
  );
  denied(save(&store, MEMBER, "Another"), StackProblem::Full);
  drop(store);
  let error = crate::verify_backup(&path)
    .err()
    .context("accepted an excess library")?;
  assert!(format!("{error:#}").contains("exceeds capacity"));
  Ok(())
}
