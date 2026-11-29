//! Stores personal quotes in normalized name order and enforces unique names and text.

use std::{
  num::NonZeroU64,
  ops::Bound::{self, Excluded, Included, Unbounded},
  str::FromStr as _,
};

use anyhow::{Context as _, Result, bail, ensure};
use redb::{
  ReadTransaction, ReadableDatabase as _, ReadableTable, TableDefinition, TableError,
  TableHandle as _, WriteTransaction,
};

use botge_domain::quotes::{MAX_QUOTES, Quote, QuoteName, QuoteProblem, QuoteText, QuoteVersion};

use crate::{META, Store};

type Key<'a> = (NonZeroU64, &'a str);
type Value<'a> = (&'a str, &'a str, u64);

const QUOTES: TableDefinition<'static, Key<'static>, Value<'static>> =
  TableDefinition::new("personal_quotes");
const REVISION: &str = "quote_revision";

impl Store {
  /// Reads a quote by its owner's ID and a case-insensitive name.
  ///
  /// # Errors
  ///
  /// Returns an error if the table cannot be read or a saved row is invalid.
  pub fn quote(&self, owner: NonZeroU64, name: &QuoteName) -> Result<Option<Quote>> {
    let transaction = self.0.begin_read()?;
    let table = transaction.open_table(QUOTES)?;
    let key = name.key();
    table
      .get((owner, key.as_str()))?
      .map(|value| decode(value.value()))
      .transpose()
  }

  /// Reads the owner's quote version for an exact copy of the selected message text.
  ///
  /// # Errors
  ///
  /// Returns an error if the table cannot be read or the matching row is invalid.
  pub fn quote_with_text(
    &self,
    owner: NonZeroU64,
    text: &QuoteText,
  ) -> Result<Option<QuoteVersion>> {
    let transaction = self.0.begin_read()?;
    let table = transaction.open_table(QUOTES)?;
    for row in table.range(owner_keys(owner))? {
      let (_, value) = row?;
      if value.value().1 == text.as_str() {
        return Ok(Some(decode(value.value())?.version));
      }
    }
    Ok(None)
  }

  /// Lists one owner's quotes in normalized name order.
  ///
  /// # Errors
  ///
  /// Returns an error if the table cannot be read or a saved row is invalid.
  pub fn quotes(&self, owner: NonZeroU64) -> Result<Vec<Quote>> {
    let transaction = self.0.begin_read()?;
    let table = transaction.open_table(QUOTES)?;
    table
      .range(owner_keys(owner))?
      .map(|row| decode(row?.1.value()))
      .collect()
  }

  /// Saves a quote only if the owner has room and its name and text are both unused.
  ///
  /// # Errors
  ///
  /// Returns a quote problem for a duplicate or full collection, or a database error.
  pub fn save_quote(&self, owner: NonZeroU64, name: &QuoteName, text: &QuoteText) -> Result<()> {
    let transaction = self.0.begin_write()?;
    {
      let mut table = transaction.open_table(QUOTES)?;
      let key = name.key();
      ensure!(
        table.get((owner, key.as_str()))?.is_none(),
        QuoteProblem::DuplicateName
      );
      let mut count = 0;
      for row in table.range(owner_keys(owner))? {
        let (_, value) = row?;
        ensure!(
          value.value().1 != text.as_str(),
          QuoteProblem::DuplicateText
        );
        count += 1;
      }
      ensure!(count < MAX_QUOTES, QuoteProblem::Full);
      let revision = next_revision(&transaction)?;
      drop(table.insert(
        (owner, key.as_str()),
        (name.as_str(), text.as_str(), revision),
      )?)
    };
    Ok(transaction.commit()?)
  }

  /// Renames the selected version atomically, keeping the text and owner unchanged.
  ///
  /// # Errors
  ///
  /// Returns a quote problem if the source is missing or stale, the name is in use,
  /// or a database error occurs.
  pub fn rename_quote(
    &self,
    owner: NonZeroU64,
    version: &QuoteVersion,
    name: &QuoteName,
  ) -> Result<()> {
    let transaction = self.0.begin_write()?;
    {
      let mut table = transaction.open_table(QUOTES)?;
      let from = version.name.key();
      let to = name.key();
      let old = selected(&table, (owner, &from), version.revision)?;
      ensure!(
        from == to || table.get((owner, to.as_str()))?.is_none(),
        QuoteProblem::DuplicateName
      );
      let revision = next_revision(&transaction)?;
      drop(table.remove((owner, from.as_str()))?);
      drop(table.insert(
        (owner, to.as_str()),
        (name.as_str(), old.as_str(), revision),
      )?)
    };
    Ok(transaction.commit()?)
  }

  /// Deletes a matching saved version without changing the original Discord message.
  ///
  /// # Errors
  ///
  /// Returns a quote problem if the quote is missing or stale, or a database error.
  pub fn delete_quote(&self, owner: NonZeroU64, version: &QuoteVersion) -> Result<()> {
    let transaction = self.0.begin_write()?;
    {
      let mut table = transaction.open_table(QUOTES)?;
      let name = version.name.key();
      let key = (owner, name.as_str());
      let Some(value) = table.remove(key)? else {
        bail!(QuoteProblem::Missing);
      };
      ensure!(value.value().2 == version.revision, QuoteProblem::Stale)
    };
    Ok(transaction.commit()?)
  }
}

/// Creates the additive quote table for databases that have never stored quotes.
///
/// # Errors
///
/// Returns an error if the table is unreadable or missing after quotes have been saved.
pub(super) fn initialize(transaction: &WriteTransaction) -> Result<()> {
  if saved_revision(&transaction.open_table(META)?)?.is_some() {
    ensure!(
      transaction
        .list_tables()?
        .any(|table| table.name() == QUOTES.name()),
      "The personal quote table is missing from a database with saved quote history"
    );
  }
  drop(transaction.open_table(QUOTES)?);
  Ok(())
}

/// Checks saved quotes when present, including backups from before quotes were added.
///
/// # Errors
///
/// Returns an error for unreadable tables or invalid records, keys, or revisions.
pub(super) fn verify(transaction: &ReadTransaction) -> Result<()> {
  let last_revision = match transaction.open_table(META) {
    Ok(table) => saved_revision(&table)?,
    Err(TableError::TableDoesNotExist(_)) => None,
    Err(error) => return Err(error.into()),
  };
  let table = match transaction.open_table(QUOTES) {
    Ok(table) => table,
    Err(TableError::TableDoesNotExist(_)) if last_revision.is_none() => return Ok(()),
    Err(error) => return Err(error.into()),
  };
  for row in table.iter()? {
    let (key, value) = row?;
    let quote = decode(value.value())?;
    ensure!(
      quote.version.name.key() == key.value().1,
      "Invalid quote lookup key"
    );
    ensure!(
      last_revision.is_some_and(|last| (1..=last).contains(&quote.version.revision)),
      "Invalid personal quote revision"
    );
  }
  Ok(())
}

/// Reads the last assigned quote revision from either kind of metadata transaction.
///
/// # Errors
///
/// Returns a database error if the revision is unreadable.
fn saved_revision(table: &impl ReadableTable<&'static str, u64>) -> Result<Option<u64>> {
  Ok(table.get(REVISION)?.map(|value| value.value()))
}

/// Allocates a revision that never repeats, even after deletion and database reopen.
///
/// # Errors
///
/// Returns an error if sequencing cannot be persisted or the counter is exhausted.
fn next_revision(transaction: &WriteTransaction) -> Result<u64> {
  let mut meta = transaction.open_table(META)?;
  let previous = saved_revision(&meta)?.unwrap_or_default();
  let revision = previous
    .checked_add(1)
    .context("Quote revision limit reached")?;
  drop(meta.insert(REVISION, revision)?);
  Ok(revision)
}

/// Bounds iteration to one owner, including the final possible Discord user ID.
fn owner_keys(owner: NonZeroU64) -> (Bound<Key<'static>>, Bound<Key<'static>>) {
  (
    Included((owner, "")),
    owner
      .checked_add(1)
      .map_or(Unbounded, |next| Excluded((next, ""))),
  )
}

/// Reads the text for the selected version from the same transaction as its mutation.
///
/// # Errors
///
/// Returns an error if the selected row is missing, stale, or unreadable.
fn selected(
  table: &impl ReadableTable<Key<'static>, Value<'static>>,
  key: Key<'_>,
  revision: u64,
) -> Result<String> {
  let Some(value) = table.get(key)? else {
    bail!(QuoteProblem::Missing);
  };
  let (_, text, current) = value.value();
  ensure!(current == revision, QuoteProblem::Stale);
  Ok(text.to_owned())
}

/// Rebuilds the domain record and checks persisted inputs against their invariants.
///
/// # Errors
///
/// Returns a validation error if the saved name or text is invalid.
fn decode((name, text, revision): Value<'_>) -> Result<Quote> {
  Ok(Quote {
    version: QuoteVersion {
      name: QuoteName::from_str(name)?,
      revision,
    },
    text: QuoteText::from_str(text)?,
  })
}

#[cfg(test)]
mod tests;
