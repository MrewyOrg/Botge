//! Stores private emote stack recipes and checks revisions inside write transactions.

use std::{
  num::NonZeroU64,
  ops::Bound::{self, Excluded, Included, Unbounded},
};

use anyhow::{Context as _, Result, ensure};
use redb::{
  ReadTransaction, ReadableDatabase as _, ReadableTable, TableDefinition, TableError,
  TableHandle as _, WriteTransaction,
};

use botge_domain::stacks::{
  MAX_STACKS, SavedStack, StackName, StackProblem, StackRecipe, StackScope, StackVersion,
};

use crate::{META, Store};

type Key<'a> = (NonZeroU64, NonZeroU64, &'a str);
type Value<'a> = (&'a str, &'a str, u64);

const STACKS: TableDefinition<'static, Key<'static>, Value<'static>> =
  TableDefinition::new("personal_emote_stacks");
const REVISION: &str = "emote_stack_revision";
/// The serialized recipe has at most 16 short IDs and their placement flags.
const MAX_RECIPE_BYTES: usize = 4096;

impl Store {
  /// Finds a stack by its normalized name in a single member's library.
  ///
  /// # Errors
  ///
  /// Returns an error if the table cannot be read or the matching row is invalid.
  pub fn stack(&self, scope: StackScope, name: &StackName) -> Result<Option<SavedStack>> {
    let transaction = self.0.begin_read()?;
    let table = transaction.open_table(STACKS)?;
    let last = last_revision(&transaction.open_table(META)?)?;
    let name = name.key();
    table
      .get(key(scope, &name))?
      .map(|row| decode(&name, row.value(), last))
      .transpose()
  }

  /// Lists stacks in normalized name order within the selected library.
  ///
  /// # Errors
  ///
  /// Returns an error if the table cannot be read or contains invalid or excess rows.
  pub fn stacks(&self, scope: StackScope) -> Result<Vec<SavedStack>> {
    let transaction = self.0.begin_read()?;
    let table = transaction.open_table(STACKS)?;
    let last = last_revision(&transaction.open_table(META)?)?;
    let mut stacks = Vec::new();
    for row in table.range(scope_keys(scope))? {
      ensure!(
        stacks.len() < MAX_STACKS,
        "Saved stack library exceeds capacity"
      );
      let (key, value) = row?;
      stacks.push(decode(key.value().2, value.value(), last)?);
    }
    Ok(stacks)
  }

  /// Creates a stack or replaces an existing revision, allowing an atomic rename.
  ///
  /// # Errors
  ///
  /// Returns a stack problem for a stale revision, duplicate name, or full library.
  /// Storage, serialization, and commit errors are also returned.
  pub fn save_stack(
    &self,
    scope: StackScope,
    previous: Option<&StackVersion>,
    name: &StackName,
    recipe: &StackRecipe,
  ) -> Result<StackVersion> {
    let encoded = serde_json::to_string(recipe)?;
    let name_key = name.key();
    let destination = key(scope, &name_key);
    let transaction = self.0.begin_write()?;
    let revision;
    {
      let mut table = transaction.open_table(STACKS)?;
      let mut meta = transaction.open_table(META)?;
      let last = last_revision(&meta)?;
      if let Some(version) = previous {
        let previous_key = version.name.key();
        let source = key(scope, &previous_key);
        check_revision(&table, source, version, last)?;
        if source != destination {
          ensure!(
            table.get(destination)?.is_none(),
            StackProblem::DuplicateName
          );
          drop(table.remove(source)?);
        }
      } else {
        ensure!(
          table.get(destination)?.is_none(),
          StackProblem::DuplicateName
        );
        ensure!(has_room(&table, scope)?, StackProblem::Full);
      }
      revision = next_revision(last)?;
      drop(meta.insert(REVISION, revision.get())?);
      drop(table.insert(
        destination,
        (name.as_str(), encoded.as_str(), revision.get()),
      )?)
    };
    transaction.commit()?;
    Ok(StackVersion {
      name: name.clone(),
      revision,
    })
  }

  /// Deletes a stack only if it still has the selected revision.
  ///
  /// # Errors
  ///
  /// Returns a stale stack problem if the row is missing or changed, or a database error.
  pub fn delete_stack(&self, scope: StackScope, version: &StackVersion) -> Result<()> {
    let transaction = self.0.begin_write()?;
    {
      let mut table = transaction.open_table(STACKS)?;
      let last = last_revision(&transaction.open_table(META)?)?;
      let name = version.name.key();
      let selected = key(scope, &name);
      check_revision(&table, selected, version, last)?;
      drop(table.remove(selected)?)
    };
    Ok(transaction.commit()?)
  }
}

/// Creates the additive table when the database has never saved a stack.
///
/// # Errors
///
/// Returns a database error or rejects a missing table once any revision has been assigned.
pub(super) fn initialize(transaction: &WriteTransaction) -> Result<()> {
  if last_revision(&transaction.open_table(META)?)?.is_some() {
    ensure!(
      transaction
        .list_tables()?
        .any(|table| table.name() == STACKS.name()),
      "The emote stack table is missing from a database with saved stack history"
    );
  }
  drop(transaction.open_table(STACKS)?);
  Ok(())
}

/// Verifies each saved stack and accepts backups that predate the additive table.
///
/// # Errors
///
/// Returns an error for missing required data, unreadable records, or violated invariants.
pub(super) fn verify(transaction: &ReadTransaction) -> Result<()> {
  let last = match transaction.open_table(META) {
    Ok(meta) => last_revision(&meta)?,
    Err(TableError::TableDoesNotExist(_)) => None,
    Err(error) => return Err(error.into()),
  };
  let table = match transaction.open_table(STACKS) {
    Ok(table) => table,
    Err(TableError::TableDoesNotExist(_)) if last.is_none() => return Ok(()),
    Err(error) => return Err(error.into()),
  };
  let mut library = None;
  let mut count = 0;
  for row in table.iter()? {
    let (key, value) = row?;
    let (guild, owner, name) = key.value();
    drop(decode(name, value.value(), last)?);
    if library != Some((guild, owner)) {
      library = Some((guild, owner));
      count = 0;
    }
    count += 1;
    ensure!(count <= MAX_STACKS, "Saved stack library exceeds capacity");
  }
  Ok(())
}

/// Constructs a lookup key without copying its normalized name.
const fn key(scope: StackScope, name: &str) -> Key<'_> {
  (scope.guild, scope.owner, name)
}

/// Bounds range scans to exactly the requested server and owner, including maximum IDs.
fn scope_keys(scope: StackScope) -> (Bound<Key<'static>>, Bound<Key<'static>>) {
  let end = scope.owner.checked_add(1).map_or_else(
    || {
      scope
        .guild
        .checked_add(1)
        .map_or(Unbounded, |guild| Excluded((guild, NonZeroU64::MIN, "")))
    },
    |owner| Excluded((scope.guild, owner, "")),
  );
  (Included(key(scope, "")), end)
}

/// Checks capacity with at most one library of rows examined.
///
/// # Errors
///
/// Returns a database error if a row in the range cannot be read.
fn has_room(
  table: &impl ReadableTable<Key<'static>, Value<'static>>,
  scope: StackScope,
) -> Result<bool> {
  let mut count = 0;
  for row in table.range(scope_keys(scope))?.take(MAX_STACKS) {
    row?;
    count += 1;
  }
  Ok(count < MAX_STACKS)
}

/// Validates a selected version in the same transaction as its mutation.
///
/// # Errors
///
/// Returns a stale stack problem if the row disappeared or changed, or a database error.
fn check_revision(
  table: &impl ReadableTable<Key<'static>, Value<'static>>,
  key: Key<'_>,
  version: &StackVersion,
  last: Option<NonZeroU64>,
) -> Result<()> {
  let current = table.get(key)?.context(StackProblem::Stale)?;
  let revision = checked_revision(current.value().2, last)?;
  ensure!(revision == version.revision, StackProblem::Stale);
  Ok(())
}

/// Reads a nonzero revision counter when a stack has been saved.
///
/// # Errors
///
/// Returns an error for an unreadable or zero counter.
fn last_revision(meta: &impl ReadableTable<&'static str, u64>) -> Result<Option<NonZeroU64>> {
  meta
    .get(REVISION)?
    .map(|revision| NonZeroU64::new(revision.value()).context("Invalid stack revision counter"))
    .transpose()
}

/// Computes the next revision that a save must persist.
///
/// # Errors
///
/// Returns an error if the revision counter is exhausted.
fn next_revision(last: Option<NonZeroU64>) -> Result<NonZeroU64> {
  last
    .map_or(Some(NonZeroU64::MIN), |last| last.checked_add(1))
    .context("Stack revision limit reached")
}

/// Checks that a row revision was assigned by the persisted counter.
///
/// # Errors
///
/// Returns an error if the row's revision is zero or exceeds the counter.
fn checked_revision(revision: u64, last: Option<NonZeroU64>) -> Result<NonZeroU64> {
  NonZeroU64::new(revision)
    .filter(|revision| last.is_some_and(|last| *revision <= last))
    .context("Invalid saved stack revision")
}

/// Rebuilds a validated recipe and checks the corresponding name and revision.
///
/// # Errors
///
/// Returns an error for an invalid key, name, revision, or recipe.
fn decode(
  key: &str,
  (name, json, revision): Value<'_>,
  last: Option<NonZeroU64>,
) -> Result<SavedStack> {
  let parsed = name.parse::<StackName>()?;
  ensure!(
    parsed.as_str() == name && parsed.key() == key,
    "Invalid saved stack name key"
  );
  let revision = checked_revision(revision, last)?;
  ensure!(
    json.len() <= MAX_RECIPE_BYTES,
    "Saved stack recipe exceeds its storage limit"
  );
  Ok(SavedStack {
    version: StackVersion {
      name: parsed,
      revision,
    },
    recipe: serde_json::from_str(json).context("Invalid saved stack recipe")?,
  })
}

#[cfg(test)]
mod tests;
