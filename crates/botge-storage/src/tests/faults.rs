//! Injects backend I/O failures and checks that storage APIs report them.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Fixture failures and assertion panics describe test failures"
)]

use std::{
  io,
  sync::{
    Arc,
    atomic::{AtomicIsize, Ordering},
  },
};

#[cfg(not(test))]
use crate::CatalogEditor;

use redb::{BackendError, StorageBackend, backends::InMemoryBackend};

#[cfg(test)]
use super::super::*;
#[cfg(not(test))]
use super::super::{Database, GuildEmotes, NonZeroU64, Result, Store, VoiceSettings};
#[cfg(test)]
use botge_domain::{
  quotes::{QuoteName, QuoteText},
  stacks::{Placement, StackFit, StackLayer, StackRecipe, StackScope},
};

#[derive(Debug)]
struct FaultBackend {
  memory: Arc<InMemoryBackend>,
  remaining: Arc<AtomicIsize>,
}

impl FaultBackend {
  #[expect(
    clippy::panic,
    reason = "Exercises isolation of a panicking blocking database task"
  )]
  fn check(&self) -> io::Result<()> {
    let previous = self
      .remaining
      .try_update(Ordering::SeqCst, Ordering::SeqCst, |count| {
        (count > 0).then(|| count - 1)
      });
    if matches!(previous, Err(isize::MIN)) {
      self.remaining.store(-1, Ordering::SeqCst);
      panic!("injected backend panic");
    }
    if matches!(previous, Err(0)) {
      Err(io::Error::other("injected storage I/O failure"))
    } else {
      Ok(())
    }
  }
}

impl StorageBackend for FaultBackend {
  fn len(&self) -> std::result::Result<u64, BackendError> {
    self.check()?;
    self.memory.len()
  }
  fn read(&self, offset: u64, out: &mut [u8]) -> std::result::Result<(), BackendError> {
    self.check()?;
    self.memory.read(offset, out)
  }
  fn set_len(&self, len: u64) -> std::result::Result<(), BackendError> {
    self.check()?;
    self.memory.set_len(len)
  }
  fn sync_data(&self) -> std::result::Result<(), BackendError> {
    self.check()?;
    self.memory.sync_data()
  }
  fn write(&self, offset: u64, data: &[u8]) -> std::result::Result<(), BackendError> {
    self.check()?;
    self.memory.write(offset, data)
  }
}

fn fixture() -> Result<(Store, Arc<AtomicIsize>)> {
  let remaining = Arc::new(AtomicIsize::new(-1));
  let database = Database::builder()
    .set_cache_size(0)
    .create_with_backend(FaultBackend {
      memory: Arc::new(InMemoryBackend::new()),
      remaining: Arc::clone(&remaining),
    })?;
  let store = Store::initialize(database)?;
  store.save_voice_settings(NonZeroU64::MIN, &VoiceSettings::default())?;
  store.save_guild_emotes(
    CatalogEditor::system(NonZeroU64::MIN),
    &GuildEmotes {
      allow_everyone: true,
      ..GuildEmotes::default()
    },
  )?;
  store.save_emote_border(NonZeroU64::MIN, Some(1))?;
  store.add_emote(
    CatalogEditor::system(NonZeroU64::MIN),
    botge_test_support::example("Saved", "saved"),
  )?;
  Ok((store, remaining))
}

impl Store {
  /// Creates an in-memory fixture that panics once on its next backend access.
  pub fn panic_read_fixture() -> Result<Self> {
    let (store, remaining) = fixture()?;
    remaining.store(isize::MIN, Ordering::SeqCst);
    Ok(store)
  }
}

#[test]
fn propagates_read_write_and_commit_failures() -> Result<()> {
  let guild = NonZeroU64::MIN;
  for operation in 0..17 {
    let mut failures = 0;
    for cutoff in 0..32 {
      let (store, remaining) = fixture()?;
      if operation == 16 {
        for index in 0..catalog_history::RETAINED_REVISIONS {
          let name = format!("Retained{index}");
          store.add_emote(
            CatalogEditor::system(guild),
            botge_test_support::example(&name, &name),
          )?;
        }
      }
      remaining.store(cutoff, Ordering::SeqCst);
      let result = match operation {
        0 => store.emote_border(guild).map(|_| ()),
        1 => store.save_emote_border(guild, Some(2)),
        2 => store.save_emote_border(guild, None),
        3 => store.voice_settings(guild).map(|_| ()),
        4 => store.save_voice_settings(guild, &VoiceSettings::default()),
        5 => store.all_voice_settings().map(|_| ()),
        6 => store.guild_emotes(guild).map(|_| ()),
        7 => store
          .save_guild_emotes(CatalogEditor::system(guild), &GuildEmotes::default())
          .map(drop),
        8 => store.added_emotes(guild).map(|_| ()),
        9 => store
          .add_emote(
            CatalogEditor::system(guild),
            botge_test_support::example("Next", "next"),
          )
          .map(|_| ()),
        10 => store
          .remove_emote(CatalogEditor::system(guild), "saved")
          .map(|_| ()),
        11 => store.catalog_history(guild).map(drop),
        12 => store.preview_restore(guild, 0).map(drop),
        13 => store
          .restore_catalog(CatalogEditor::system(guild), 0, 2, RestoreScope::All)
          .map(drop),
        14 => store
          .0
          .begin_read()
          .map_err(Into::into)
          .and_then(|read| catalog_history::verify(&read)),
        15 => store
          .add_emote(
            CatalogEditor::system(NonZeroU64::MAX),
            botge_test_support::example("New guild", "new"),
          )
          .map(drop),
        16 => store
          .remove_emote(CatalogEditor::system(guild), "saved")
          .map(drop),
        _ => anyhow::bail!("unexpected storage operation"),
      };
      if result.is_err() {
        failures += 1;
        // A failed commit can poison the handle; exercise subsequent transaction attempts too.
        let attempts = [
          store.voice_settings(guild).map(|_| ()),
          store.guild_emotes(guild).map(|_| ()),
          store.added_emotes(guild).map(|_| ()),
          store.emote_border(guild).map(|_| ()),
          store.all_voice_settings().map(|_| ()),
          store.catalog_history(guild).map(drop),
          store.preview_restore(guild, 0).map(drop),
          store
            .restore_catalog(CatalogEditor::system(guild), 0, 2, RestoreScope::All)
            .map(drop),
          store.save_voice_settings(guild, &VoiceSettings::default()),
          store
            .save_guild_emotes(CatalogEditor::system(guild), &GuildEmotes::default())
            .map(drop),
          store.save_emote_border(guild, Some(3)),
          store
            .remove_emote(CatalogEditor::system(guild), "saved")
            .map(|_| ()),
        ];
        assert!(attempts.iter().any(Result::is_err));
      }
      let untouched = remaining.load(Ordering::SeqCst) > 0;
      remaining.store(-1, Ordering::SeqCst);
      drop(store);
      if result.is_ok() && untouched {
        break;
      }
    }
    assert!(
      failures > 0,
      "storage operation {operation} swallowed every injected I/O failure"
    );
  }
  Ok(())
}

#[test]
fn propagates_initialization_failures_without_publishing_a_partial_store() -> Result<()> {
  let mut failures = 0;
  for cutoff in 0..32 {
    let remaining = Arc::new(AtomicIsize::new(-1));
    let database = Database::builder()
      .set_cache_size(0)
      .create_with_backend(FaultBackend {
        memory: Arc::new(InMemoryBackend::new()),
        remaining: Arc::clone(&remaining),
      })?;
    remaining.store(cutoff, Ordering::SeqCst);
    let initialized = Store::initialize(database);
    if initialized.is_err() {
      failures += 1;
    }
    let untouched = remaining.load(Ordering::SeqCst) > 0;
    remaining.store(-1, Ordering::SeqCst);
    let ok = initialized.is_ok();
    drop(initialized);
    if ok && untouched {
      break;
    }
  }
  assert!(failures > 0);
  // Reopening saved data also reads the schema marker through the failing backend.
  let mut reopen_failures = 0;
  for cutoff in 0..32 {
    let (store, remaining) = fixture()?;
    remaining.store(cutoff, Ordering::SeqCst);
    let reopened = Store::initialize(store.0);
    if reopened.is_err() {
      reopen_failures += 1;
    }
    let untouched = remaining.load(Ordering::SeqCst) > 0;
    remaining.store(-1, Ordering::SeqCst);
    let ok = reopened.is_ok();
    drop(reopened);
    if ok && untouched {
      break;
    }
  }
  assert!(reopen_failures > 0);
  Ok(())
}

#[test]
fn quotes_propagate_backend_failures_during_reads_and_transactions() -> Result<()> {
  let owner = NonZeroU64::MIN;
  let old_name: QuoteName = "Saved".parse()?;
  let new_name: QuoteName = "Next".parse()?;
  let text: QuoteText = "saved text".parse()?;
  let new_text: QuoteText = "next text".parse()?;
  for operation in 0..7 {
    let mut failures = 0;
    for cutoff in 0..32 {
      let (store, remaining) = fixture()?;
      store.save_quote(owner, &old_name, &text)?;
      for index in 0..6 {
        let name = format!("Quote {index}").parse()?;
        let padding = "x".repeat(1600);
        let text = format!("{padding}{index}").parse()?;
        store.save_quote(owner, &name, &text)?;
      }
      let saved = store
        .quote(owner, &old_name)?
        .ok_or_else(|| anyhow::anyhow!("missing fixture quote"))?;
      remaining.store(cutoff, Ordering::SeqCst);
      let result = match operation {
        0 => store.quote(owner, &old_name).map(drop),
        1 => store.quote_with_text(owner, &text).map(drop),
        2 => store.quotes(owner).map(drop),
        3 => store.save_quote(owner, &new_name, &new_text),
        4 => store.rename_quote(owner, &saved.version, &new_name),
        5 => store.delete_quote(owner, &saved.version),
        6 => store
          .0
          .begin_read()
          .map_err(Into::into)
          .and_then(|read| quotes::verify(&read)),
        _ => anyhow::bail!("unexpected quote operation"),
      };
      if result.is_err() {
        failures += 1;
        // Earlier failed writes can make both transaction entry points reject new work.
        drop(store.quote(owner, &old_name));
        drop(store.quote_with_text(owner, &text));
        drop(store.quotes(owner));
        drop(store.save_quote(owner, &new_name, &new_text));
        drop(store.rename_quote(owner, &saved.version, &new_name));
        drop(store.delete_quote(owner, &saved.version));
      }
      let untouched = remaining.load(Ordering::SeqCst) > 0;
      remaining.store(-1, Ordering::SeqCst);
      if result.is_ok() && untouched {
        break;
      }
    }
    assert!(
      failures > 0,
      "quote operation {operation} never reported a backend failure"
    );
  }
  Ok(())
}

#[test]
fn stacks_propagate_backend_failures_during_reads_and_transactions() -> Result<()> {
  let scope = StackScope {
    guild: NonZeroU64::MIN,
    owner: NonZeroU64::MIN,
  };
  let recipe = StackRecipe::new(
    vec![StackLayer {
      id: "0123456789abcdef01234567".into(),
      placement: Placement::Base,
    }],
    2,
    StackFit::Natural,
  )?;
  let old_name = "Saved".parse()?;
  let new_name = "Next".parse()?;
  for operation in 0..8 {
    let mut failures = 0;
    for cutoff in 0..32 {
      let (store, remaining) = fixture()?;
      let saved = store.save_stack(scope, None, &old_name, &recipe)?;
      for index in 0..6 {
        store.save_stack(scope, None, &format!("Stack {index}").parse()?, &recipe)?;
      }
      remaining.store(cutoff, Ordering::SeqCst);
      let result = match operation {
        0 => store.stack(scope, &old_name).map(drop),
        1 => store.stacks(scope).map(drop),
        2 => store.save_stack(scope, None, &new_name, &recipe).map(drop),
        3 => store
          .save_stack(scope, Some(&saved), &new_name, &recipe)
          .map(drop),
        4 => store
          .save_stack(scope, Some(&saved), &old_name, &recipe)
          .map(drop),
        5 => store.delete_stack(scope, &saved),
        6 => store
          .0
          .begin_read()
          .map_err(Into::into)
          .and_then(|read| stacks::verify(&read)),
        7 => store
          .0
          .begin_write()
          .map_err(Into::into)
          .and_then(|write| stacks::initialize(&write)),
        _ => anyhow::bail!("unexpected stack operation"),
      };
      if result.is_err() {
        failures += 1;
        drop(store.stack(scope, &old_name));
        drop(store.stacks(scope));
        drop(store.save_stack(scope, None, &new_name, &recipe));
        drop(store.save_stack(scope, Some(&saved), &new_name, &recipe));
        drop(store.delete_stack(scope, &saved));
      }
      let untouched = remaining.load(Ordering::SeqCst) > 0;
      remaining.store(-1, Ordering::SeqCst);
      if result.is_ok() && untouched {
        break;
      }
    }
    assert!(
      failures > 0,
      "stack operation {operation} never reported a backend failure"
    );
  }
  Ok(())
}
