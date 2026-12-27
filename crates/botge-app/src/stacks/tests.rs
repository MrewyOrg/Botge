//! Exercises preview, persistence, replay, and private control lifetimes together.

use anyhow::ensure;
use axum::{Router, http::StatusCode, routing::get};
use botge_domain::{providers::Providers, stacks::Placement};
use botge_storage::{AddEmoteOutcome, CatalogEditor, Store};
use botge_test_support::{SEVEN_ID, TestServer, example, png_dimensions, png_pixel};

use crate::tickets::MAX_OWNER_TICKETS;

use super::*;

const SCOPE: StackScope = StackScope {
  guild: NonZeroU64::MIN,
  owner: NonZeroU64::MIN,
};
const OVERLAY: &str = "aaaaaaaaaaaaaaaaaaaaaaaa";
const SECOND_BASE: &str = "bbbbbbbbbbbbbbbbbbbbbbbb";
const BROKEN: &str = "cccccccccccccccccccccccc";

struct Fixture {
  _directory: tempfile::TempDir,
  store: Arc<Store>,
  app: Application,
  media: TestServer,
}

impl Fixture {
  /// Starts a local media endpoint and a real temporary library.
  ///
  /// # Errors
  ///
  /// Returns a fixture, application, or storage setup error.
  async fn new() -> Result<Self> {
    let png = png_pixel()?;
    let media = TestServer::start(Router::new().route(
      "/7tv/emote/{id}/2x.png",
      get(
        move |axum::extract::Path(id): axum::extract::Path<String>| {
          let png = png.clone();
          async move {
            if id == BROKEN {
              (StatusCode::NOT_FOUND, Vec::new())
            } else {
              (StatusCode::OK, png)
            }
          }
        },
      ),
    ))
    .await?;
    let dir = tempfile::tempdir()?;
    let store = Arc::new(Store::open(&dir.path().join("stacks.redb"))?);
    let app = Application::new(
      Providers {
        seven_added: true,
        ..Default::default()
      },
      Arc::clone(&store),
    )?;
    let fixture = Self {
      _directory: dir,
      store,
      app,
      media,
    };
    fixture.add("First Base", SEVEN_ID, Placement::Base)?;
    Ok(fixture)
  }

  /// Adds a fixture emote with a media variant and the chosen catalog flag.
  ///
  /// # Errors
  ///
  /// Returns an error if the catalog write fails or the emote is not added.
  fn add(&self, name: &str, id: &str, placement: Placement) -> Result<()> {
    let mut emote = example(name, id);
    emote.sizes.insert(2, emote.image.clone());
    emote.overlaying = placement == Placement::Overlay;
    ensure!(
      self
        .store
        .add_emote(CatalogEditor::system(SCOPE.guild), emote)?
        == AddEmoteOutcome::Added
    );
    Ok(())
  }

  /// Removes a fixture from the catalog.
  ///
  /// # Errors
  ///
  /// Returns an error if the emote is missing or the write fails.
  fn remove(&self, id: &str) -> Result<()> {
    ensure!(
      self
        .store
        .remove_emote(CatalogEditor::system(SCOPE.guild), id)?
    );
    Ok(())
  }

  /// Submits a newly opened editor.
  ///
  /// # Errors
  ///
  /// Returns errors from opening or submitting the editor.
  async fn preview(&self, name: &str, layers: &str, limit: usize) -> Result<StackPreview> {
    let form = self.app.open_stack_editor(SCOPE)?;
    self
      .app
      .preview_stack(
        SCOPE,
        &form.token,
        StackFields {
          name: name.to_owned(),
          layers: layers.to_owned(),
          ..Default::default()
        },
        Some(&self.media.origin),
        limit,
      )
      .await
  }
}

/// Reads the size of a successful still image.
///
/// # Errors
///
/// Returns an error for a rejected render or an invalid PNG.
fn png_size(comp: Composition) -> Result<(u32, u32)> {
  match comp {
    Composition::Image(image) => png_dimensions(&image.bytes),
    Composition::Text(reason) => Err(anyhow::anyhow!("expected rendered image: {reason}")),
  }
}

/// Returns the committed revision or surfaces an unexpected retry response.
///
/// # Errors
///
/// Returns the reason a save could not commit.
fn saved(result: StackSave) -> Result<StackVersion> {
  match result {
    StackSave::Saved(version) => Ok(version),
    StackSave::Retry { error, .. } => Err(error),
  }
}

/// Compares a denied operation's error with the expected stack problem.
///
/// # Panics
///
/// Panics if the operation succeeds or fails for a different reason.
fn denied<T>(result: Result<T>, reason: StackProblem) {
  assert_eq!(
    result.err().and_then(|error| error.downcast().ok()),
    Some(reason)
  );
}

/// Compares the actual image layout at preview, replay, and re-edit.
///
/// # Errors
///
/// Returns an unexpected fixture or operation error.
///
/// # Panics
///
/// Panics if an observed result differs from the expected behavior.
#[tokio::test]
async fn infers_overlay_order_and_preserves_the_preview_after_catalog_edits() -> Result<()> {
  let fixture = Fixture::new().await?;
  fixture.add("Cloud", OVERLAY, Placement::Overlay)?;
  fixture.add("Second Base", SECOND_BASE, Placement::Base)?;
  let preview = fixture
    .preview(
      "Cloud line",
      "first base\nCloud\n\nCloud\nSecond Base",
      usize::MAX,
    )
    .await?;
  let original = png_size(preview.output)?;
  fixture.remove(OVERLAY)?;
  fixture.add("Renamed Cloud", OVERLAY, Placement::Base)?;

  let version = saved(fixture.app.save_stack_draft(SCOPE, &preview.token).await?)?;
  let saved = fixture
    .store
    .stack(SCOPE, &version.name)?
    .context("expected saved stack")?;
  assert_eq!(
    saved
      .recipe
      .layers()
      .iter()
      .map(|layer| layer.placement)
      .collect::<Vec<_>>(),
    [
      Placement::Base,
      Placement::Overlay,
      Placement::Overlay,
      Placement::Base,
    ]
  );
  let current = fixture
    .app
    .render_saved_stack(SCOPE, "Cloud line", Some(&fixture.media.origin))
    .await?;
  assert_eq!(png_size(current)?, original);
  let page = fixture
    .app
    .open_stack_page(SCOPE)
    .await?
    .context("expected page")?;
  let editor = fixture.app.edit_stack_on_page(SCOPE, &page.token)?;
  let current = fixture
    .app
    .preview_stack(
      SCOPE,
      &editor.token,
      editor.fields,
      Some(&fixture.media.origin),
      usize::MAX,
    )
    .await?;
  assert!(png_size(current.output)?.0 > original.0);
  Ok(())
}

/// Checks membership in the enabled catalog at each use of a stack.
///
/// # Errors
///
/// Returns an unexpected fixture or operation error.
///
/// # Panics
///
/// Panics if an observed result differs from the expected behavior.
#[tokio::test]
async fn rechecks_catalog_availability_before_save_and_post() -> Result<()> {
  let fixture = Fixture::new().await?;
  let preview = fixture.preview("Demo", "First Base", usize::MAX).await?;
  png_size(preview.output)?;
  fixture.remove(SEVEN_ID)?;
  let StackSave::Retry { error, token } =
    fixture.app.save_stack_draft(SCOPE, &preview.token).await?
  else {
    bail!("expected an editable retry")
  };
  assert_eq!(error.downcast_ref(), Some(&StackProblem::Unavailable(1)));
  assert_eq!(
    fixture.app.edit_stack_draft(SCOPE, &token)?.fields.layers,
    "First Base"
  );
  assert_eq!(fixture.store.stacks(SCOPE)?, Vec::<SavedStack>::new());

  fixture.add("First Base", SEVEN_ID, Placement::Base)?;
  let preview = fixture.preview("Demo", "First Base", usize::MAX).await?;
  let version = saved(fixture.app.save_stack_draft(SCOPE, &preview.token).await?)?;
  let disabled = Application::new(Providers::default(), Arc::clone(&fixture.store))?;
  denied(
    disabled
      .render_saved_stack(SCOPE, version.name.as_str(), None)
      .await,
    StackProblem::Unavailable(1),
  );
  fixture.remove(SEVEN_ID)?;
  denied(
    fixture
      .app
      .render_saved_stack(SCOPE, version.name.as_str(), None)
      .await,
    StackProblem::Unavailable(1),
  );
  Ok(())
}

/// Checks corrections after invalid catalog input, rendering failure, and upload overflow.
///
/// # Errors
///
/// Returns an unexpected fixture or operation error.
///
/// # Panics
///
/// Panics if an observed result differs from the expected behavior.
#[tokio::test]
async fn keeps_unsaved_edits_recoverable_when_preview_fails() -> Result<()> {
  let fixture = Fixture::new().await?;
  fixture.add("Cloud", OVERLAY, Placement::Overlay)?;
  fixture.add("Broken", BROKEN, Placement::Base)?;
  for (layers, limit, error) in [
    ("Cloud\nFirst Base", usize::MAX, "Put a base emote first"),
    ("First", usize::MAX, "Layer 1 is unavailable"),
    ("Broken", usize::MAX, "Could not load or render"),
    ("First Base", 1, "exceeds Discord's upload limit"),
  ] {
    let preview = fixture.preview("Try Again", layers, limit).await?;
    assert!(matches!(preview.output, Composition::Text(text) if text.contains(error)));
    denied(
      fixture.app.save_stack_draft(SCOPE, &preview.token).await,
      StackProblem::Stale,
    );
    let editor = fixture.app.edit_stack_draft(SCOPE, &preview.token)?;
    assert_eq!(editor.fields.layers, layers);
  }
  assert_eq!(fixture.store.stacks(SCOPE)?, Vec::<SavedStack>::new());
  Ok(())
}

/// Checks scope, action, expiry, stale revisions, and one-use writes.
///
/// # Errors
///
/// Returns an unexpected fixture or operation error.
///
/// # Panics
///
/// Panics if an observed result differs from the expected behavior.
#[tokio::test]
async fn controls_are_scope_and_action_bound_and_mutations_are_one_use() -> Result<()> {
  let fixture = Fixture::new().await?;
  let preview = fixture
    .preview("Ordering", "First Base", usize::MAX)
    .await?;
  let other = NonZeroU64::MIN.saturating_add(1);
  for foreign in [
    StackScope {
      owner: other,
      ..SCOPE
    },
    StackScope {
      guild: other,
      ..SCOPE
    },
  ] {
    denied(
      fixture.app.save_stack_draft(foreign, &preview.token).await,
      StackProblem::Stale,
    );
  }
  denied(
    fixture.app.cancel_stack_deletion(SCOPE, &preview.token),
    StackProblem::Stale,
  );
  let abandoned = fixture.app.edit_stack_draft(SCOPE, &preview.token)?;
  let version = saved(fixture.app.save_stack_draft(SCOPE, &preview.token).await?)?;
  denied(
    fixture
      .app
      .preview_stack(SCOPE, &abandoned.token, abandoned.fields, None, usize::MAX)
      .await,
    StackProblem::Stale,
  );
  denied(
    fixture.app.save_stack_draft(SCOPE, &preview.token).await,
    StackProblem::Stale,
  );

  let page = fixture
    .app
    .open_stack_page(SCOPE)
    .await?
    .context("expected page")?;
  let cancel = fixture.app.open_stack_deletion(SCOPE, &page.token)?;
  fixture.app.cancel_stack_deletion(SCOPE, &cancel.token)?;
  denied(
    fixture
      .app
      .confirm_stack_deletion(SCOPE, &cancel.token)
      .await,
    StackProblem::Stale,
  );
  let stale = fixture.app.open_stack_deletion(SCOPE, &page.token)?;
  let editor = fixture.app.edit_stack_on_page(SCOPE, &page.token)?;
  let preview = fixture
    .app
    .preview_stack(
      SCOPE,
      &editor.token,
      editor.fields,
      Some(&fixture.media.origin),
      usize::MAX,
    )
    .await?;
  assert!(
    saved(fixture.app.save_stack_draft(SCOPE, &preview.token).await?)?.revision > version.revision
  );
  denied(
    fixture
      .app
      .confirm_stack_deletion(SCOPE, &stale.token)
      .await,
    StackProblem::Stale,
  );

  tokio::time::pause();
  let editor = fixture.app.open_stack_editor(SCOPE)?;
  tokio::time::advance(FORM_LIFETIME).await;
  denied(
    fixture
      .app
      .preview_stack(
        SCOPE,
        &editor.token,
        StackFields::default(),
        None,
        usize::MAX,
      )
      .await,
    StackProblem::Stale,
  );
  Ok(())
}

/// Replaces a draft only when an editor created from it is submitted.
///
/// # Errors
///
/// Returns a fixture or application error.
///
/// # Panics
///
/// Panics if opening a form discards the draft or two forms can replace it.
#[tokio::test]
async fn competing_corrections_can_only_replace_a_draft_once() -> Result<()> {
  let fixture = Fixture::new().await?;
  let preview = fixture.preview("Demo", "Wrong name", usize::MAX).await?;
  let mut first = fixture.app.edit_stack_draft(SCOPE, &preview.token)?;
  let mut reopened = fixture.app.edit_stack_draft(SCOPE, &preview.token)?;
  assert_eq!(reopened.fields.layers, first.fields.layers);
  first.fields.layers = "First Base".into();
  reopened.fields.layers = "First Base".into();
  let cache = Some(&fixture.media.origin);
  let (left, right) = tokio::join!(
    fixture
      .app
      .preview_stack(SCOPE, &first.token, first.fields, cache, usize::MAX),
    fixture
      .app
      .preview_stack(SCOPE, &reopened.token, reopened.fields, cache, usize::MAX),
  );
  let (corrected, error) = match (left, right) {
    (Ok(preview), Err(error)) | (Err(error), Ok(preview)) => (preview, error),
    results => bail!("expected one correction to succeed, got {results:?}"),
  };
  assert_eq!(error.downcast_ref(), Some(&StackProblem::Stale));
  png_size(corrected.output)?;
  denied(
    fixture.app.edit_stack_draft(SCOPE, &preview.token),
    StackProblem::Stale,
  );
  Ok(())
}

/// Gives a correction form its full lifetime even when opened near draft expiry.
///
/// # Errors
///
/// Returns a fixture or application error.
///
/// # Panics
///
/// Panics if the outstanding correction expires before the form's own deadline.
#[tokio::test]
async fn a_correction_form_keeps_its_source_through_the_submission_window() -> Result<()> {
  let fixture = Fixture::new().await?;
  let draft = fixture.preview("Demo", "Wrong name", usize::MAX).await?;
  tokio::time::pause();
  tokio::time::advance(VIEW_LIFETIME.saturating_sub(Duration::from_secs(1))).await;
  let mut editor = fixture.app.edit_stack_draft(SCOPE, &draft.token)?;
  tokio::time::advance(FORM_LIFETIME.saturating_sub(Duration::from_secs(1))).await;
  editor.fields.name.clear();
  let corrected = fixture
    .app
    .preview_stack(SCOPE, &editor.token, editor.fields, None, usize::MAX)
    .await?;
  assert!(
    matches!(corrected.output, Composition::Text(text) if text.contains("Enter a stack name"))
  );
  denied(
    fixture.app.edit_stack_draft(SCOPE, &draft.token),
    StackProblem::Stale,
  );
  Ok(())
}

/// Refuses a correction at capacity without extending its source draft.
///
/// # Errors
///
/// Returns a fixture or application error.
///
/// # Panics
///
/// Panics if a denied correction extends the draft or checks capacity before its scope.
#[tokio::test]
async fn a_full_ticket_pool_preserves_the_drafts_original_deadline() -> Result<()> {
  let fixture = Fixture::new().await?;
  let draft = fixture.preview("Demo", "Wrong name", usize::MAX).await?;
  tokio::time::pause();
  let remaining = Duration::from_secs(1);
  tokio::time::advance(VIEW_LIFETIME.saturating_sub(remaining)).await;
  let form = fixture.app.open_stack_editor(SCOPE)?;
  for _ in 2..MAX_OWNER_TICKETS {
    fixture.app.open_stack_editor(SCOPE)?;
  }

  let other_guild = StackScope {
    guild: SCOPE.guild.saturating_add(1),
    ..SCOPE
  };
  denied(
    fixture.app.edit_stack_draft(other_guild, &draft.token),
    StackProblem::Stale,
  );
  denied(
    fixture.app.edit_stack_draft(SCOPE, &form.token),
    StackProblem::Stale,
  );
  denied(
    fixture.app.edit_stack_draft(SCOPE, &draft.token),
    StackProblem::Busy,
  );
  tokio::time::advance(remaining).await;
  denied(
    fixture.app.edit_stack_draft(SCOPE, &draft.token),
    StackProblem::Stale,
  );
  Ok(())
}

/// Preserves the input for correction when an existing name wins the save.
///
/// # Errors
///
/// Returns any unexpected fixture or application error.
///
/// # Panics
///
/// Panics if a duplicate name can be saved or the submitted layers are lost.
#[tokio::test]
async fn duplicate_saves_leave_an_edit_only_retry() -> Result<()> {
  let fixture = Fixture::new().await?;
  let first = fixture.preview("Taken", "First Base", usize::MAX).await?;
  saved(fixture.app.save_stack_draft(SCOPE, &first.token).await?)?;
  let duplicate = fixture.preview("taken", "First Base", usize::MAX).await?;
  let StackSave::Retry { error, token } = fixture
    .app
    .save_stack_draft(SCOPE, &duplicate.token)
    .await?
  else {
    bail!("duplicate save should allow correction")
  };
  assert_eq!(error.downcast_ref(), Some(&StackProblem::DuplicateName));
  denied(
    fixture.app.save_stack_draft(SCOPE, &duplicate.token).await,
    StackProblem::Stale,
  );
  denied(
    fixture.app.save_stack_draft(SCOPE, &token).await,
    StackProblem::Stale,
  );
  let editor = fixture.app.edit_stack_draft(SCOPE, &token)?;
  assert_eq!(editor.fields.name, "taken");
  assert_eq!(editor.fields.layers, "First Base");
  Ok(())
}

/// Verifies admission happens before stack lookup and catalog resolution.
///
/// # Errors
///
/// Returns an unexpected fixture or application error.
///
/// # Panics
///
/// Panics if a saturated renderer does not return a busy result.
#[tokio::test]
async fn rejects_preview_and_post_before_lookup_when_all_render_slots_are_busy() -> Result<()> {
  let fixture = Fixture::new().await?;
  let permits = u32::try_from(crate::RENDER_SLOTS)?;
  let _permit = fixture.app.render_slot.try_acquire_many(permits)?;
  let preview = fixture.preview("Demo", "Missing name", usize::MAX).await?;
  let post = fixture
    .app
    .render_saved_stack(SCOPE, "No such stack", None)
    .await?;
  for output in [preview.output, post] {
    assert!(matches!(output, Composition::Text(text) if text.contains("rendering a few too many")));
  }
  Ok(())
}

/// Rejects controls redeemed by the wrong action and fields beyond Discord's bounds.
///
/// # Errors
///
/// Returns an unexpected fixture or application error.
///
/// # Panics
///
/// Panics if a control of one kind is accepted by another action.
#[tokio::test]
async fn rejects_mismatched_controls_and_oversized_fields() -> Result<()> {
  let fixture = Fixture::new().await?;
  assert!(fixture.app.open_stack_page(SCOPE).await?.is_none());
  let form = fixture.app.open_stack_editor(SCOPE)?;
  denied(
    fixture.app.edit_stack_on_page(SCOPE, &form.token),
    StackProblem::Stale,
  );
  denied(
    fixture.app.save_stack_draft(SCOPE, &form.token).await,
    StackProblem::Stale,
  );
  denied(
    fixture
      .app
      .move_stack_page(SCOPE, &form.token, PageMove::Next)
      .await,
    StackProblem::Stale,
  );
  denied(
    fixture.app.open_stack_deletion(SCOPE, &form.token),
    StackProblem::Stale,
  );
  denied(
    fixture.app.cancel_stack_deletion(SCOPE, &form.token),
    StackProblem::Stale,
  );
  denied(
    fixture
      .app
      .render_saved_stack(SCOPE, "bad/name", None)
      .await,
    StackProblem::Name,
  );
  denied(
    fixture.app.render_saved_stack(SCOPE, "Nothing", None).await,
    StackProblem::Missing,
  );
  for (fields, problem) in [
    (
      StackFields {
        name: "a".repeat(usize::from(MAX_STACK_NAME) * 3 + 1),
        ..StackFields::default()
      },
      StackProblem::Name,
    ),
    (
      StackFields {
        fit: "naturals".to_owned(),
        ..StackFields::default()
      },
      StackProblem::Fit,
    ),
  ] {
    denied(
      fixture
        .app
        .preview_stack(SCOPE, &form.token, fields, None, usize::MAX)
        .await,
      problem,
    );
  }
  Ok(())
}

/// Expires an edit whose stack was deleted and reports a full control pool.
///
/// # Errors
///
/// Returns an unexpected fixture or application error.
///
/// # Panics
///
/// Panics if a stale edit saves or a full pool issues another control.
#[tokio::test]
async fn rejects_edits_of_deleted_stacks_and_controls_beyond_capacity() -> Result<()> {
  let fixture = Fixture::new().await?;
  fixture.add("Cloud", OVERLAY, Placement::Overlay)?;
  let preview = fixture
    .preview("Pair", "First Base\nCloud", usize::MAX)
    .await?;
  saved(fixture.app.save_stack_draft(SCOPE, &preview.token).await?)?;
  let page = fixture
    .app
    .open_stack_page(SCOPE)
    .await?
    .context("expected page")?;
  denied(
    fixture
      .app
      .preview_stack(SCOPE, &page.token, StackFields::default(), None, usize::MAX)
      .await,
    StackProblem::Stale,
  );
  let editor = fixture.app.edit_stack_on_page(SCOPE, &page.token)?;
  assert_eq!(
    editor.fields.layers,
    format!("7tv:{SEVEN_ID}\n7tv:{OVERLAY}")
  );
  let edit = fixture
    .app
    .preview_stack(
      SCOPE,
      &editor.token,
      editor.fields,
      Some(&fixture.media.origin),
      usize::MAX,
    )
    .await?;
  let version = fixture
    .store
    .stack(SCOPE, &"Pair".parse()?)?
    .context("expected saved stack")?
    .version;
  fixture.store.delete_stack(SCOPE, &version)?;
  denied(
    fixture.app.save_stack_draft(SCOPE, &edit.token).await,
    StackProblem::Stale,
  );
  denied(
    fixture.app.edit_stack_draft(SCOPE, &edit.token),
    StackProblem::Stale,
  );

  let mut opened = 0;
  while fixture.app.open_stack_editor(SCOPE).is_ok() {
    opened += 1;
  }
  assert!(opened < MAX_OWNER_TICKETS);
  denied(fixture.app.open_stack_editor(SCOPE), StackProblem::Busy);
  denied(
    fixture.app.edit_stack_on_page(SCOPE, &page.token),
    StackProblem::Busy,
  );
  denied(
    fixture.app.open_stack_deletion(SCOPE, &page.token),
    StackProblem::Busy,
  );
  fixture.store.save_stack(
    SCOPE,
    None,
    &"Again".parse()?,
    &StackRecipe::new(
      vec![botge_domain::stacks::StackLayer {
        id: SEVEN_ID.into(),
        placement: Placement::Base,
      }],
      2,
      botge_domain::stacks::StackFit::Natural,
    )?,
  )?;
  denied(fixture.app.open_stack_page(SCOPE).await, StackProblem::Busy);
  Ok(())
}

/// Explains invalid options, unusable media, and worker failures in the private preview.
///
/// # Errors
///
/// Returns an unexpected fixture or application error.
///
/// # Panics
///
/// Panics if a failure is hidden or reported with the wrong reason.
#[tokio::test]
async fn previews_explain_invalid_options_and_unusable_media() -> Result<()> {
  use tracing::instrument::WithSubscriber as _;

  let fixture = Fixture::new().await?;
  let mut offsite = example("Offsite", OVERLAY);
  offsite.image = "https://example.com/offsite.png".into();
  offsite.sizes.insert(2, offsite.image.clone());
  fixture
    .store
    .add_emote(CatalogEditor::system(SCOPE.guild), offsite)?;
  for (layers, scale, fit, reason) in [
    ("First Base", "9", "", "provider scale"),
    ("First Base", "", "wide", "overlay fit"),
    ("\n", "", "", "Enter 1 to"),
    ("Offsite", "", "", "Layer 1 is unavailable"),
  ] {
    let form = fixture.app.open_stack_editor(SCOPE)?;
    let preview = fixture
      .app
      .preview_stack(
        SCOPE,
        &form.token,
        StackFields {
          name: "Options".into(),
          layers: layers.into(),
          scale: scale.into(),
          fit: fit.into(),
        },
        Some(&fixture.media.origin),
        usize::MAX,
      )
      .await?;
    assert!(
      matches!(&preview.output, Composition::Text(text) if text.contains(reason)),
      "{layers:?} {scale:?} {fit:?}"
    );
  }

  let fixture = || Application::new(Providers::default(), Arc::new(Store::panic_read_fixture()?));
  let logs = botge_test_support::TestLogs::default();
  let app = fixture()?;
  let form = app.open_stack_editor(SCOPE)?;
  let preview = app
    .preview_stack(
      SCOPE,
      &form.token,
      StackFields {
        name: "Worker".into(),
        layers: "Saved".into(),
        ..StackFields::default()
      },
      None,
      usize::MAX,
    )
    .with_subscriber(logs.subscriber())
    .await?;
  assert!(matches!(preview.output, Composition::Text(text) if text.contains("Could not load")));
  assert!(logs.text()?.contains("emote stack preview failed"));
  for error in [
    fixture()?.open_stack_page(SCOPE).await.err(),
    fixture()?.stack_names(SCOPE, "").await.err(),
    fixture()?
      .render_saved_stack(SCOPE, "Saved", None)
      .await
      .err(),
  ] {
    let error = error.context("expected a worker error")?;
    assert!(error.downcast_ref::<StackProblem>().is_none());
  }
  Ok(())
}

/// Lets only one of two overlapping requests retire the same control.
///
/// # Errors
///
/// Returns an unexpected fixture or application error.
///
/// # Panics
///
/// Panics if an unknown control is accepted or a page moves twice.
#[tokio::test]
async fn overlapping_requests_cannot_reuse_a_retired_control() -> Result<()> {
  let fixture = Fixture::new().await?;
  denied(
    fixture.app.edit_stack_on_page(SCOPE, "unknown"),
    StackProblem::Stale,
  );
  denied(
    fixture
      .app
      .move_stack_page(SCOPE, "unknown", PageMove::Next)
      .await,
    StackProblem::Stale,
  );
  denied(
    fixture.app.open_stack_deletion(SCOPE, "unknown"),
    StackProblem::Stale,
  );
  for name in ["Alpha", "Beta"] {
    let preview = fixture.preview(name, "First Base", usize::MAX).await?;
    saved(fixture.app.save_stack_draft(SCOPE, &preview.token).await?)?;
  }
  assert_eq!(
    fixture.app.stack_names(SCOPE, " BE ").await?,
    ["Beta".parse::<StackName>()?]
  );
  let page = fixture
    .app
    .open_stack_page(SCOPE)
    .await?
    .context("expected page")?;
  let (first, second) = tokio::join!(
    fixture
      .app
      .move_stack_page(SCOPE, &page.token, PageMove::Next),
    fixture
      .app
      .move_stack_page(SCOPE, &page.token, PageMove::Next),
  );
  let moved = match (first, second) {
    (Ok(Some(moved)), Err(error)) | (Err(error), Ok(Some(moved))) => {
      assert_eq!(error.downcast_ref(), Some(&StackProblem::Stale));
      moved
    }
    _ => bail!("expected exactly one move"),
  };
  assert_eq!(moved.page.item.version.name.as_str(), "Beta");

  let form = fixture.app.open_stack_editor(SCOPE)?;
  let fill = async { while fixture.app.open_stack_editor(SCOPE).is_ok() {} };
  let (preview, ()) = tokio::join!(
    fixture.app.preview_stack(
      SCOPE,
      &form.token,
      StackFields {
        name: "Late".into(),
        layers: "First Base".into(),
        ..StackFields::default()
      },
      Some(&fixture.media.origin),
      usize::MAX,
    ),
    fill,
  );
  denied(preview, StackProblem::Busy);
  Ok(())
}
