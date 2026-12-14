//! Exercises revision retention, authorization scope, and transaction ordering offline.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Fixture errors and assertion panics describe test failures"
)]

use std::{assert_matches, sync::Barrier, thread};

use botge_domain::emotes::{Emote, GuildEmotes};
use botge_test_support::{SEVEN_ID, example};
use proptest::{
  prelude::{Just, Strategy, prop_oneof},
  test_runner::{Config, TestCaseError, TestRunner},
};

use super::*;
use crate::AddEmoteOutcome;

const EDITOR: CatalogEditor = CatalogEditor {
  guild: NonZeroU64::MIN,
  actor: Some(NonZeroU64::MAX),
};

#[test]
fn reopens_and_restores_settings_and_additions_in_one_revision() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let path = directory.path().join("history.redb");
  let store = Store::open(&path)?;
  let original = GuildEmotes {
    allow_everyone: true,
    ..GuildEmotes::default()
  };
  assert_eq!(store.catalog_history(EDITOR.guild)?.revisions, []);
  store.save_guild_emotes(EDITOR, &original)?;
  assert_eq!(
    store.add_emote(EDITOR, example("Wave", "1"))?,
    AddEmoteOutcome::Added
  );
  store.save_guild_emotes(EDITOR, &GuildEmotes::default())?;
  assert!(store.remove_emote(EDITOR, "1")?);
  drop(store);

  crate::verify_backup(&path)?;
  let store = Store::open(&path)?;
  let preview = store
    .preview_restore(EDITOR.guild, 2)?
    .context("missing preview")?;
  assert_eq!((preview.current_revision, preview.target_revision), (4, 2));
  assert_eq!(preview.added, ["Wave"]);
  assert_eq!(preview.restored_settings, original);
  assert_eq!(preview.current_settings, GuildEmotes::default());
  assert_eq!(
    store.restore_catalog(EDITOR, 2, 4, RestoreScope::SettingsOnly)?,
    RestoreOutcome::AdditionsDisabled
  );
  assert_eq!(
    store.restore_catalog(EDITOR, 2, 4, RestoreScope::All)?,
    RestoreOutcome::Restored(5)
  );
  assert_eq!(
    store.added_emotes(EDITOR.guild)?,
    vec![example("Wave", "1")]
  );
  assert_eq!(store.guild_emotes(EDITOR.guild)?, original);
  let history = store.catalog_history(EDITOR.guild)?;
  assert_eq!(history.current_revision, 5);
  let entry = history.revisions.first().context("missing revision")?;
  assert_eq!(entry.edit, CatalogEdit::Restored { revision: 2 });
  assert_eq!(entry.actor_id, Some(NonZeroU64::MAX.to_string()));
  assert_eq!(
    store.restore_catalog(EDITOR, 2, 5, RestoreScope::All)?,
    RestoreOutcome::Unchanged
  );
  assert_eq!(
    store.restore_catalog(EDITOR, 4, 5, RestoreScope::All)?,
    RestoreOutcome::Restored(6)
  );
  assert_eq!(store.added_emotes(EDITOR.guild)?, []);
  Ok(())
}

#[test]
fn isolates_and_expires_revisions_without_changing_saved_catalogs() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let store = Store::open(&directory.path().join("revisions.redb"))?;
  let other = CatalogEditor::system(NonZeroU64::MAX);
  store.add_emote(other, example("Other", "1"))?;
  for id in 1..=RETAINED_REVISIONS + 1 {
    store.save_guild_emotes(
      EDITOR,
      &GuildEmotes {
        allowed_roles: vec![id.to_string()],
        ..GuildEmotes::default()
      },
    )?;
  }
  let history = store.catalog_history(EDITOR.guild)?;
  assert_eq!(history.current_revision, RETAINED_REVISIONS + 1);
  assert_eq!(u64::try_from(history.revisions.len())?, RETAINED_REVISIONS);
  assert_eq!(
    history.revisions.last().map(|entry| entry.revision),
    Some(2)
  );
  assert!(store.preview_restore(EDITOR.guild, 1)?.is_none());
  assert_eq!(
    store.restore_catalog(EDITOR, 1, history.current_revision, RestoreScope::All)?,
    RestoreOutcome::Missing
  );
  assert_eq!(
    store.restore_catalog(other, 1, 0, RestoreScope::All)?,
    RestoreOutcome::Stale
  );
  assert_eq!(
    store.added_emotes(other.guild)?,
    vec![example("Other", "1")]
  );
  let empty = CatalogEditor::system(NonZeroU64::new(2).context("invalid fixture guild")?);
  assert_eq!(
    store.restore_catalog(empty, 0, 0, RestoreScope::All)?,
    RestoreOutcome::Missing
  );
  Ok(())
}

#[test]
fn commits_only_one_concurrent_restore_and_skips_denied_edits() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let store = Store::open(&directory.path().join("concurrent.redb"))?;
  assert!(!store.remove_emote(EDITOR, "absent")?);
  assert_eq!(store.catalog_history(EDITOR.guild)?.revisions, []);

  let first = example("First", "1");
  store.add_emote(EDITOR, first.clone())?;
  store.add_emote(EDITOR, example("Second", "2"))?;
  assert_eq!(
    store.add_emote(EDITOR, first)?,
    AddEmoteOutcome::DuplicateId
  );
  let revisions = store.catalog_history(EDITOR.guild)?;
  assert_eq!(revisions.current_revision, 2);
  assert_eq!(revisions.revisions.len(), 3);

  let start = Barrier::new(2);
  let (first, second) = thread::scope(|scope| -> Result<_> {
    let run = |revision| {
      let start = &start;
      let store = &store;
      scope.spawn(move || {
        start.wait();
        store.restore_catalog(EDITOR, revision, 2, RestoreScope::All)
      })
    };
    let left = run(0);
    let right = run(1);
    Ok((
      left
        .join()
        .map_err(|_panic| anyhow::anyhow!("first restore panicked"))??,
      right
        .join()
        .map_err(|_panic| anyhow::anyhow!("second restore panicked"))??,
    ))
  })?;
  assert_matches!(
    (first, second),
    (RestoreOutcome::Restored(3), RestoreOutcome::Stale)
      | (RestoreOutcome::Stale, RestoreOutcome::Restored(3))
  );
  assert_eq!(store.catalog_history(EDITOR.guild)?.current_revision, 3);
  Ok(())
}

#[test]
fn first_edit_preserves_an_older_catalog_without_history_tables() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let path = directory.path().join("legacy.redb");
  {
    let store = Store::open(&path)?;
    let transaction = store.0.begin_write()?;
    assert!(transaction.delete_table(REVISIONS)?);
    assert!(transaction.delete_table(SNAPSHOTS)?);
    // Earlier releases could store additional feed fields. A save retains the 7TV values.
    transaction.open_table(GUILD_EMOTES)?.insert(
      EDITOR.guild,
      r#"{"allowEveryone":true,"unusedFeed":"value"}"#,
    )?;
    transaction.commit()?
  };
  crate::verify_backup(&path)?;
  let store = Store::open(&path)?;
  let original = store.guild_emotes(EDITOR.guild)?;
  assert!(original.allow_everyone);
  assert_eq!(store.catalog_history(EDITOR.guild)?.revisions, []);
  store.save_guild_emotes(EDITOR, &GuildEmotes::default())?;
  let preview = store
    .preview_restore(EDITOR.guild, 0)?
    .context("missing baseline")?;
  assert_eq!(preview.restored_settings, original);
  assert_eq!(
    store.restore_catalog(EDITOR, 0, 1, RestoreScope::SettingsOnly)?,
    RestoreOutcome::Restored(2)
  );
  assert_eq!(store.guild_emotes(EDITOR.guild)?, original);
  Ok(())
}

#[test]
fn preview_distinguishes_updated_entries_and_order_from_adds_and_removes() {
  let first = example("First", "1");
  let second = example("Second", "2");
  let current = CatalogSnapshot {
    additions: vec![first.clone(), second.clone(), example("Removed", "3")],
    ..CatalogSnapshot::default()
  };
  let target = CatalogSnapshot {
    additions: vec![
      second,
      Emote {
        name: "Renamed".into(),
        ..first
      },
      example("Added", "4"),
    ],
    ..CatalogSnapshot::default()
  };
  let preview = CatalogPreview::compare(5, 2, &current, &target);
  assert_eq!(preview.added, ["Added"]);
  assert_eq!(preview.removed, ["Removed"]);
  assert_eq!(preview.updated, ["Renamed"]);
  assert!(preview.order_changed);
}

#[test]
fn protects_edits_from_an_older_binary_after_a_downgrade() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let store = Store::open(&directory.path().join("downgraded.redb"))?;
  store.add_emote(EDITOR, example("Added", "1"))?;
  // An older binary can update the live policy without appending a revision.
  store.save_json(
    GUILD_EMOTES,
    EDITOR.guild,
    &GuildEmotes {
      allow_everyone: true,
      ..GuildEmotes::default()
    },
  )?;
  // Ordinary edits are refused and write nothing until an administrator restores a revision.
  let refused = store.add_emote(EDITOR, example("Next", "2"));
  assert!(refused.is_err_and(|error| error.is::<CatalogDrift>()
    && error.to_string() == "the live catalog changed outside its recorded history"));
  let refused = store.remove_emote(EDITOR, "1");
  assert!(refused.is_err_and(|error| error.is::<CatalogDrift>()));
  let refused = store.save_guild_emotes(EDITOR, &GuildEmotes::default());
  assert!(refused.is_err_and(|error| error.is::<CatalogDrift>()));
  assert!(store.guild_emotes(EDITOR.guild)?.allow_everyone);
  assert_eq!(store.added_emotes(EDITOR.guild)?.len(), 1);
  assert_eq!(store.catalog_history(EDITOR.guild)?.current_revision, 1);

  // Unchanged saves and duplicate additions still answer without writing.
  assert!(!store.save_guild_emotes(
    EDITOR,
    &GuildEmotes {
      allow_everyone: true,
      ..GuildEmotes::default()
    }
  )?);
  assert_eq!(
    store.add_emote(EDITOR, example("Other", "1"))?,
    AddEmoteOutcome::DuplicateId
  );

  // Restoring the recorded revision resolves the drift, then ordinary edits work again.
  assert_eq!(
    store.restore_catalog(EDITOR, 1, 1, RestoreScope::All)?,
    RestoreOutcome::Restored(2)
  );
  assert!(!store.guild_emotes(EDITOR.guild)?.allow_everyone);
  assert_eq!(
    store.add_emote(EDITOR, example("Next", "2"))?,
    AddEmoteOutcome::Added
  );
  Ok(())
}

#[test]
fn restoring_the_live_state_records_a_drifted_catalog() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let store = Store::open(&directory.path().join("adopt.redb"))?;
  store.add_emote(EDITOR, example("Added", "1"))?;
  store.remove_emote(EDITOR, "1")?;
  // An older binary writes the additions of revision 1 back without recording a revision.
  store.save_json(ADDED_EMOTES, EDITOR.guild, &vec![example("Added", "1")])?;
  assert_eq!(
    store.restore_catalog(EDITOR, 1, 2, RestoreScope::All)?,
    RestoreOutcome::Restored(3)
  );
  assert_eq!(
    store.restore_catalog(EDITOR, 1, 3, RestoreScope::All)?,
    RestoreOutcome::Unchanged
  );
  assert!(store.remove_emote(EDITOR, "1")?);
  Ok(())
}

#[test]
fn a_settings_only_restore_resolves_drift_in_the_additions() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let store = Store::open(&directory.path().join("settings-only.redb"))?;
  store.add_emote(EDITOR, example("Added", "1"))?;
  // An older binary adds an emote without recording a revision, and additions are off.
  let drifted = vec![example("Added", "1"), example("Stray", "2")];
  store.save_json(ADDED_EMOTES, EDITOR.guild, &drifted)?;
  let everyone = GuildEmotes {
    allow_everyone: true,
    ..GuildEmotes::default()
  };
  assert!(
    store
      .save_guild_emotes(EDITOR, &everyone)
      .is_err_and(|error| error.is::<CatalogDrift>())
  );
  // No recorded revision has these additions, yet the restore records the live additions
  // with the selected settings instead of refusing, so the guild is tracked again.
  assert_eq!(
    store.restore_catalog(EDITOR, 1, 1, RestoreScope::SettingsOnly)?,
    RestoreOutcome::Restored(2)
  );
  assert_eq!(store.added_emotes(EDITOR.guild)?, drifted);
  assert!(store.save_guild_emotes(EDITOR, &everyone)?);
  // Once tracked, a settings-only restore that would change additions is refused as before.
  assert_eq!(
    store.restore_catalog(EDITOR, 1, 3, RestoreScope::SettingsOnly)?,
    RestoreOutcome::AdditionsDisabled
  );
  Ok(())
}

#[test]
fn rejects_backups_with_missing_or_mismatched_history_records() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let guild = EDITOR.guild;
  for fault in [
    "missing",
    "wrong-key",
    "wrong-revision",
    "unreadable",
    "unreadable-metadata",
    "missing-table",
  ] {
    let path = directory.path().join(format!("history-{fault}.redb"));
    {
      let store = Store::open(&path)?;
      store.add_emote(EDITOR, example("Wave", "1"))?;
      let write = store.0.begin_write()?;
      match fault {
        "missing" => {
          write.open_table(SNAPSHOTS)?.remove((guild, 0))?;
        }
        "wrong-key" => {
          let mut table = write.open_table(SNAPSHOTS)?;
          let saved = table
            .remove((guild, 0))?
            .context("missing fixture snapshot")?
            .value()
            .to_owned();
          table.insert((guild, 3), saved.as_str())?;
        }
        "wrong-revision" => {
          let different =
            serde_json::to_string(&CatalogRevision::new(3, 0, None, CatalogEdit::Baseline))?;
          write
            .open_table(REVISIONS)?
            .insert((guild, 0), different.as_str())?;
        }
        "unreadable" => {
          write
            .open_table(SNAPSHOTS)?
            .insert((guild, 0), "not a snapshot")?;
        }
        "unreadable-metadata" => {
          write
            .open_table(REVISIONS)?
            .insert((guild, 0), "not metadata")?;
        }
        "missing-table" => {
          assert!(write.delete_table(REVISIONS)?);
        }
        _ => anyhow::bail!("unknown history fault"),
      }
      write.commit()?
    };
    let error = crate::verify_backup(&path)
      .err()
      .context("incomplete history was accepted")?;
    assert_eq!(error.to_string(), "could not verify catalog history");
  }
  Ok(())
}

#[test]
fn preserves_live_catalog_after_a_failed_history_write() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let store = Store::open(&directory.path().join("revision-limit.redb"))?;
  let guild = EDITOR.guild;
  let original = example("Wave", "1");
  store.add_emote(EDITOR, original.clone())?;
  let transaction = store.0.begin_write()?;
  let metadata = serde_json::to_string(&CatalogRevision::new(
    u64::MAX,
    0,
    None,
    CatalogEdit::Baseline,
  ))?;
  transaction
    .open_table(REVISIONS)?
    .insert((guild, u64::MAX), metadata.as_str())?;
  let live = serde_json::to_string(&CatalogSnapshot {
    additions: vec![original.clone()],
    ..CatalogSnapshot::default()
  })?;
  transaction
    .open_table(SNAPSHOTS)?
    .insert((guild, u64::MAX), live.as_str())?;
  transaction.commit()?;

  let error = store
    .remove_emote(EDITOR, "1")
    .err()
    .context("revision must not wrap")?;
  assert_eq!(error.to_string(), "catalog revision limit reached");
  assert_eq!(store.added_emotes(guild)?, [original]);
  assert_eq!(store.catalog_history(guild)?.current_revision, u64::MAX);
  Ok(())
}

#[test]
fn reports_corrupt_history_and_live_policy_during_inspection() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let guild = EDITOR.guild;
  let store = Store::open(&directory.path().join("corrupt-history.redb"))?;
  store.add_emote(EDITOR, example("Wave", "1"))?;
  let transaction = store.0.begin_write()?;
  transaction
    .open_table(REVISIONS)?
    .insert((guild, 1), "not metadata")?;
  transaction
    .open_table(SNAPSHOTS)?
    .insert((guild, 1), "not a snapshot")?;
  transaction
    .open_table(GUILD_EMOTES)?
    .insert(guild, "not a policy")?;
  transaction.commit()?;

  assert_matches!(store.catalog_history(guild), Err(_));
  assert_matches!(store.preview_restore(guild, 1), Err(_));
  assert_matches!(store.preview_restore(guild, 0), Err(_));
  store.invalidate_table("guild_emotes")?;
  assert_matches!(store.preview_restore(guild, 0), Err(_));
  assert_eq!(store.added_emotes(guild)?, [example("Wave", "1")]);
  Ok(())
}

/// Emote IDs and names drawn by random catalog traces; few enough that they collide.
const TRACE_EMOTES: u64 = 6;
/// Highest revision a random preview or restore names; long traces retain some and expire others.
const TRACE_REVISIONS: u64 = 60;
/// Longest random catalog trace, long enough to expire revisions past [`RETAINED_REVISIONS`].
const TRACE_STEPS: usize = 128;

/// One step of a random catalog trace, in the format `lake exe catalog_traces` reads.
#[derive(Clone, Debug)]
enum CatalogOp {
  Add {
    id: u64,
    name: u64,
    detail: u64,
  },
  Remove {
    id: u64,
  },
  Settings {
    policy: u64,
  },
  Untracked {
    id: u64,
    name: u64,
    detail: u64,
  },
  Preview {
    revision: u64,
  },
  /// Without `expected`, the step confirms against the current revision, as a fresh preview does.
  Restore {
    revision: u64,
    expected: Option<u64>,
    settings_only: bool,
  },
}

/// Builds the emote a trace names by number; `detail` 1 marks it animated.
fn trace_emote(id: u64, name: u64, detail: u64) -> Emote {
  Emote {
    animated: detail == 1,
    ..example(&format!("e{name}"), &id.to_string())
  }
}

/// Maps a trace policy number to a valid policy: bit 0 allows everyone, bit 1 selects a set.
fn trace_policy(policy: u64) -> GuildEmotes {
  GuildEmotes {
    allow_everyone: policy & 1 == 1,
    seven_tv_set: (policy & 2 == 2).then(|| SEVEN_ID.to_owned()),
    allowed_roles: Vec::new(),
  }
}

/// The trace number of a policy built by [`trace_policy`].
fn policy_number(policy: &GuildEmotes) -> u64 {
  u64::from(policy.allow_everyone) + 2 * u64::from(policy.seven_tv_set.is_some())
}

fn catalog_op_strategy() -> impl Strategy<Value = CatalogOp> {
  let emote = || (1..=TRACE_EMOTES, 1..=TRACE_EMOTES, 0..=1_u64);
  let revision = 0..=TRACE_REVISIONS;
  prop_oneof![
    5 => emote().prop_map(|(id, name, detail)| CatalogOp::Add { id, name, detail }),
    3 => (1..=TRACE_EMOTES).prop_map(|id| CatalogOp::Remove { id }),
    2 => (0..=3_u64).prop_map(|policy| CatalogOp::Settings { policy }),
    1 => emote().prop_map(|(id, name, detail)| CatalogOp::Untracked { id, name, detail }),
    2 => revision.clone().prop_map(|revision| CatalogOp::Preview { revision }),
    3 => (
      revision.clone(),
      prop_oneof![4 => Just(None), 1 => revision.prop_map(Some)],
      proptest::bool::ANY,
    )
      .prop_map(|(revision, expected, settings_only)| CatalogOp::Restore {
        revision,
        expected,
        settings_only,
      }),
  ]
}

/// Formats an ordinary edit's outcome, or `Drift` when [`CatalogDrift`] refused it.
///
/// # Errors
///
/// Returns every other storage error.
fn trace_edit<T>(result: Result<T>, format: impl FnOnce(T) -> String) -> Result<String> {
  match result {
    Ok(outcome) => Ok(format(outcome)),
    Err(error) if error.is::<CatalogDrift>() => Ok("Drift".to_owned()),
    Err(error) => Err(error),
  }
}

/// Runs one step against `store` and returns its encoding and its outcome.
///
/// # Errors
///
/// Returns storage errors.
fn run_catalog_op(store: &Store, op: &CatalogOp) -> Result<(String, String)> {
  let guild = EDITOR.guild;
  Ok(match *op {
    CatalogOp::Add { id, name, detail } => (
      format!("A {id} {name} {detail}"),
      trace_edit(
        store.add_emote(EDITOR, trace_emote(id, name, detail)),
        |outcome| format!("{outcome:?}"),
      )?,
    ),
    CatalogOp::Remove { id } => (
      format!("R {id}"),
      trace_edit(store.remove_emote(EDITOR, &id.to_string()), |removed| {
        removed.to_string()
      })?,
    ),
    CatalogOp::Settings { policy } => (
      format!("S {policy}"),
      trace_edit(
        store.save_guild_emotes(EDITOR, &trace_policy(policy)),
        |_| "Saved".to_owned(),
      )?,
    ),
    CatalogOp::Untracked { id, name, detail } => {
      let mut additions = store.added_emotes(guild)?;
      let key = id.to_string();
      if !additions.iter().any(|entry| entry.id == key) {
        additions.push(trace_emote(id, name, detail));
        let transaction = store.0.begin_write()?;
        write_live(&transaction, ADDED_EMOTES, guild, &additions)?;
        transaction.commit()?;
      }
      (format!("U {id} {name} {detail}"), "Written".to_owned())
    }
    CatalogOp::Preview { revision } => (
      format!("P {revision}"),
      store.preview_restore(guild, revision)?.map_or_else(
        || "None".to_owned(),
        |preview| {
          format!(
            "Preview({},{},{},{},{},{},{},{})",
            preview.current_revision,
            preview.target_revision,
            preview.added.join("."),
            preview.removed.join("."),
            preview.updated.join("."),
            preview.order_changed,
            policy_number(&preview.current_settings),
            policy_number(&preview.restored_settings),
          )
        },
      ),
    ),
    CatalogOp::Restore {
      revision,
      expected,
      settings_only,
    } => {
      let expected = match expected {
        Some(expected) => expected,
        None => store.catalog_history(guild)?.current_revision,
      };
      let (scope, code) = if settings_only {
        (RestoreScope::SettingsOnly, "S")
      } else {
        (RestoreScope::All, "A")
      };
      (
        format!("X {revision} {expected} {code}"),
        format!(
          "{:?}",
          store.restore_catalog(EDITOR, revision, expected, scope)?
        ),
      )
    }
  })
}

/// Encodes the retained revisions, live policy and live additions as the Lean runner does.
///
/// # Errors
///
/// Returns storage errors.
fn catalog_digest(store: &Store) -> Result<String> {
  let guild = EDITOR.guild;
  let revisions: Vec<String> = store
    .catalog_history(guild)?
    .revisions
    .iter()
    .map(|entry| entry.revision.to_string())
    .collect();
  let additions: Vec<String> = store
    .added_emotes(guild)?
    .iter()
    .map(|entry| format!("{}:{}:{}", entry.id, entry.name, u8::from(entry.animated)))
    .collect();
  Ok(format!(
    "r={}|s={}|a={}",
    revisions.join("."),
    policy_number(&store.guild_emotes(guild)?),
    additions.join(".")
  ))
}

/// Runs random catalog traces against a real database and prints each with its outcomes.
///
/// `botge-dev proofs core` replays every printed trace through the Lean model
/// (`lake exe catalog_traces`) and requires the same outcome, retained revisions, live policy and
/// live additions after every step. `PROPTEST_CASES` and `PROPTEST_RNG_SEED` choose how many traces
/// run and reproduce a run.
///
/// # Errors
///
/// Returns an error if a temporary database cannot be created or a storage call fails.
#[test]
fn conformance_random_catalog_traces_match_lean_specification() -> Result<()> {
  let mut runner = TestRunner::new(Config {
    failure_persistence: None,
    ..Config::default()
  });
  runner
    .run(
      &proptest::collection::vec(catalog_op_strategy(), 1..=TRACE_STEPS),
      |trace| {
        let fail = |error: anyhow::Error| TestCaseError::fail(error.to_string());
        let database = redb::Database::builder()
          .create_with_backend(redb::backends::InMemoryBackend::new())
          .map_err(|error| fail(error.into()))?;
        let store = Store::initialize(database).map_err(fail)?;
        let mut steps = Vec::with_capacity(trace.len());
        let mut outcomes = Vec::with_capacity(trace.len());
        for op in &trace {
          let (step, outcome) = run_catalog_op(&store, op).map_err(fail)?;
          let history = store.catalog_history(EDITOR.guild).map_err(fail)?;
          if u64::try_from(history.revisions.len()).map_err(|error| fail(error.into()))?
            > RETAINED_REVISIONS
          {
            return Err(TestCaseError::fail("retained revisions exceeded bound"));
          }
          if !history
            .revisions
            .is_sorted_by(|left, right| left.revision > right.revision)
          {
            return Err(TestCaseError::fail("revisions must be strictly decreasing"));
          }
          if let Some(newest) = history.revisions.first()
            && newest.revision != history.current_revision
          {
            return Err(TestCaseError::fail(
              "newest revision must match current_revision",
            ));
          }
          steps.push(step);
          outcomes.push(format!(
            "{outcome}|{}",
            catalog_digest(&store).map_err(fail)?
          ));
        }
        let read = store.0.begin_read().map_err(|error| fail(error.into()))?;
        verify(&read).map_err(fail)?;
        println!(
          "RANDOM-CATALOG: {} => {}",
          steps.join(","),
          outcomes.join(";")
        );
        Ok(())
      },
    )
    .map_err(|failure| anyhow::anyhow!("{failure}"))
}
