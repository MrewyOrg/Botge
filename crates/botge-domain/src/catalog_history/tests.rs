//! Unit tests for catalog revision constructors, serde tags, and preview diffs.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Fixture errors and assertion panics describe test failures"
)]

use anyhow::Result;

use super::*;
use crate::emotes::tests::example;

#[test]
fn catalog_revision_records_optional_actor_and_edit_roundtrips_json() -> Result<()> {
  let actor = NonZeroU64::new(42);
  let with_actor = CatalogRevision::new(7, 1_700_000_000, actor, CatalogEdit::Settings);
  assert_eq!(with_actor.revision, 7);
  assert_eq!(with_actor.recorded_at, 1_700_000_000);
  assert_eq!(with_actor.actor_id.as_deref(), Some("42"));
  assert_eq!(with_actor.edit, CatalogEdit::Settings);

  let system_rev = CatalogRevision::new(0, 0, None, CatalogEdit::Baseline);
  assert_eq!(system_rev.actor_id, None);
  let serialized = serde_json::to_value(&with_actor)?;
  assert_eq!(serialized.get("actorId"), Some(&serde_json::json!("42")));
  assert_eq!(
    serialized.pointer("/edit/type"),
    Some(&serde_json::json!("settings"))
  );

  let edits = [
    CatalogEdit::Baseline,
    CatalogEdit::Added {
      emote_id: "id-1".into(),
      name: "Wave".into(),
    },
    CatalogEdit::Removed {
      emote_id: "id-2".into(),
      name: "Bye".into(),
    },
    CatalogEdit::Settings,
    CatalogEdit::Restored { revision: 3 },
  ];
  for edit in &edits {
    let encoded = serde_json::to_string(edit)?;
    let decoded: CatalogEdit = serde_json::from_str(&encoded)?;
    assert_eq!(&decoded, edit);
  }
  assert!(
    serde_json::to_string(&CatalogEdit::Added {
      emote_id: "a".into(),
      name: "b".into(),
    })?
    .contains(r#""emoteId":"a""#)
  );
  Ok(())
}

#[test]
fn preview_compare_tracks_empty_diffs_reorders_and_settings() {
  const EMPTY: [&str; 0] = [];
  let empty = CatalogSnapshot::default();
  let empty_preview = CatalogPreview::compare(1, 0, &empty, &empty);
  assert_eq!(empty_preview.added, EMPTY);
  assert_eq!(empty_preview.removed, EMPTY);
  assert_eq!(empty_preview.updated, EMPTY);
  assert!(!empty_preview.order_changed);

  let first = example("First", "1");
  let second = example("Second", "2");
  let third = example("Third", "3");
  let current = CatalogSnapshot {
    settings: GuildEmotes {
      allow_everyone: true,
      ..GuildEmotes::default()
    },
    additions: vec![first.clone(), second, third.clone()],
  };

  // Identical snapshot produces empty diff and no reorder.
  let same = CatalogPreview::compare(4, 4, &current, &current);
  assert_eq!(same.added, EMPTY);
  assert_eq!(same.removed, EMPTY);
  assert_eq!(same.updated, EMPTY);
  assert!(!same.order_changed);
  assert!(same.current_settings.allow_everyone);
  assert!(same.restored_settings.allow_everyone);

  // Adding and removing while preserving relative order of remaining entries keeps `order_changed == false`.
  let ordered_target = CatalogSnapshot {
    settings: GuildEmotes::default(),
    additions: vec![
      first,
      Emote {
        animated: true,
        ..third
      },
      example("Fourth", "4"),
    ],
  };
  let ordered = CatalogPreview::compare(4, 2, &current, &ordered_target);
  assert_eq!(ordered.added, ["Fourth"]);
  assert_eq!(ordered.removed, ["Second"]);
  assert_eq!(ordered.updated, ["Third"]);
  assert!(!ordered.order_changed);
  assert!(ordered.current_settings.allow_everyone);
  assert!(!ordered.restored_settings.allow_everyone);

  // Swapping two surviving entries flips `order_changed == true`.
  let reordered_target = CatalogSnapshot {
    settings: GuildEmotes::default(),
    additions: vec![example("Third", "3"), example("First", "1")],
  };
  let reordered = CatalogPreview::compare(4, 1, &current, &reordered_target);
  assert!(reordered.order_changed);
  assert_eq!(reordered.removed, ["Second"]);
  assert_eq!(reordered.added, EMPTY);
  assert_eq!(reordered.updated, EMPTY);
}
