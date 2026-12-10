//! Exercises private quote workflows without the Discord adapter.

use anyhow::Context as _;
use botge_storage::Store;

use crate::tickets::{MAX_OWNER_TICKETS, MAX_TICKETS};

use super::*;

const OWNER: NonZeroU64 = NonZeroU64::MIN;
const OTHER: NonZeroU64 = NonZeroU64::MAX;

/// Creates an application with a temporary quote database.
///
/// # Errors
///
/// Returns an error if setup fails.
fn application(dir: &tempfile::TempDir) -> Result<Application> {
  let store = Store::open(&dir.path().join("quotes.redb"))?;
  Application::new(
    botge_domain::providers::Providers::default(),
    Arc::new(store),
  )
}

/// Checks the application's denial reason.
///
/// # Panics
///
/// Panics if the operation succeeds or returns a different error.
fn denied<T>(result: Result<T>, reason: QuoteProblem) {
  assert_eq!(
    result.err().and_then(|error| error.downcast().ok()),
    Some(reason)
  );
}

/// Saves a fixture quote through the same form as the Discord adapter.
///
/// # Errors
///
/// Returns an error if the quote cannot be saved.
///
/// # Panics
///
/// Panics if the application issues a different form or reports a different change.
async fn save(app: &Application, owner: NonZeroU64, name: &str, text: &str) -> Result<()> {
  let form = app
    .quote_message_form(owner, text, QuoteMessageAction::Save)
    .await?;
  assert!(matches!(form.kind, QuoteFormKind::Save));
  assert_eq!(
    app.submit_quote_form(owner, &form.token, name).await?,
    QuoteChange::Saved(QuoteName::from_str(name)?)
  );
  Ok(())
}

/// Checks that browsing and lookup respect ownership and rotate controls.
///
/// # Errors
/// Returns any fixture setup or unexpected operation error.
///
/// # Panics
/// Panics if an observed outcome differs from the expected one.
#[tokio::test]
async fn private_browsing_filters_names_and_redeems_navigation_once() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let app = application(&dir)?;
  assert!(app.open_quote_page(OWNER).await?.is_none());
  save(&app, OWNER, "Zebra", "last").await?;
  save(&app, OWNER, "Alpha", "first").await?;
  save(&app, OTHER, "Alphabeta", "someone else's text").await?;
  assert_eq!(
    app.quote_names(OWNER, " AL ").await?,
    vec![QuoteName::from_str("Alpha")?]
  );
  assert_eq!(
    app.personal_quote(OWNER, "zEbRa").await?.text.as_str(),
    "last"
  );
  denied(
    app.personal_quote(OTHER, "Zebra").await,
    QuoteProblem::Missing,
  );
  denied(app.personal_quote(OTHER, "").await, QuoteProblem::Name);

  let first = app
    .open_quote_page(OWNER)
    .await?
    .context("missing first page")?;
  assert_eq!(first.page.item.text.as_str(), "first");
  assert_eq!((first.page.index, first.page.total), (0, 2));
  denied(
    app.quote_page_form(OTHER, &first.token, QuotePageAction::Rename),
    QuoteProblem::Owner,
  );
  denied(
    app
      .move_quote_page(OTHER, &first.token, PageMove::Next)
      .await,
    QuoteProblem::Owner,
  );
  let next = app
    .move_quote_page(OWNER, &first.token, PageMove::Next)
    .await?
    .context("missing second page")?;
  assert_eq!(next.page.item.text.as_str(), "last");
  assert_eq!((next.page.index, next.page.total), (1, 2));
  denied(
    app
      .move_quote_page(OWNER, &first.token, PageMove::Next)
      .await,
    QuoteProblem::Stale,
  );
  denied(
    app.quote_page_form(OWNER, &first.token, QuotePageAction::Delete),
    QuoteProblem::Stale,
  );
  let last = app
    .move_quote_page(OWNER, &next.token, PageMove::Next)
    .await?
    .context("missing clamped page")?;
  assert_eq!(last.page.index, 1);
  let first = app
    .move_quote_page(OWNER, &last.token, PageMove::Previous)
    .await?
    .context("missing previous page")?;
  assert_eq!(first.page.index, 0);
  Ok(())
}

/// Checks validation and denial at each stage of a quote mutation.
///
/// # Errors
/// Returns any fixture setup or unexpected operation error.
///
/// # Panics
/// Panics if an observed outcome differs from the expected one.
#[tokio::test]
async fn message_forms_validate_owner_text_and_name() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let app = application(&dir)?;
  denied(
    app
      .quote_message_form(OWNER, "\n", QuoteMessageAction::Save)
      .await,
    QuoteProblem::Text,
  );
  let form = app
    .quote_message_form(OWNER, "first", QuoteMessageAction::Save)
    .await?;
  denied(
    app.submit_quote_form(OTHER, &form.token, "Stolen").await,
    QuoteProblem::Owner,
  );
  denied(
    app.submit_quote_form(OWNER, &form.token, "").await,
    QuoteProblem::Name,
  );
  // The rejected name left the form usable; the valid one spends it.
  assert_eq!(
    app.submit_quote_form(OWNER, &form.token, "Alpha").await?,
    QuoteChange::Saved(QuoteName::from_str("Alpha")?)
  );
  denied(
    app.submit_quote_form(OWNER, &form.token, "Replay").await,
    QuoteProblem::Stale,
  );
  save(&app, OWNER, "Zebra", "last").await?;
  denied(
    app
      .quote_message_form(OWNER, "first", QuoteMessageAction::Save)
      .await,
    QuoteProblem::DuplicateText,
  );
  denied(
    app
      .quote_message_form(OTHER, "first", QuoteMessageAction::Delete)
      .await,
    QuoteProblem::Missing,
  );
  let other_save = app
    .quote_message_form(OWNER, "third", QuoteMessageAction::Save)
    .await?;
  denied(
    app
      .submit_quote_form(OWNER, &other_save.token, "aLPha")
      .await,
    QuoteProblem::DuplicateName,
  );
  Ok(())
}

/// Checks that two submissions of one Save form, as two "Try again" modals can send, save the
/// quote once.
///
/// # Errors
///
/// Returns any fixture setup or unexpected operation error.
///
/// # Panics
///
/// Panics if a submission reports a different outcome.
#[tokio::test]
async fn a_save_form_submitted_twice_at_once_saves_once() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let app = application(&dir)?;
  let form = app
    .quote_message_form(OWNER, "only once", QuoteMessageAction::Save)
    .await?;
  let (first, second) = tokio::join!(
    app.submit_quote_form(OWNER, &form.token, "One"),
    app.submit_quote_form(OWNER, &form.token, "Two"),
  );
  assert_eq!(first?, QuoteChange::Saved(QuoteName::from_str("One")?));
  denied(second, QuoteProblem::Stale);
  let page = app
    .open_quote_page(OWNER)
    .await?
    .context("missing quote page")?;
  assert_eq!(page.page.total, 1);

  // A rejected name puts the form back with its deadline, and the reopened form still works.
  let retry = app
    .quote_message_form(OWNER, "second", QuoteMessageAction::Save)
    .await?;
  denied(
    app.submit_quote_form(OWNER, &retry.token, "one").await,
    QuoteProblem::DuplicateName,
  );
  assert!(matches!(
    app.reopen_quote_form(OWNER, &retry.token)?.kind,
    QuoteFormKind::Save
  ));
  assert_eq!(
    app.submit_quote_form(OWNER, &retry.token, "Second").await?,
    QuoteChange::Saved(QuoteName::from_str("Second")?)
  );
  Ok(())
}

/// Checks that rename and delete operate on the selected quote version.
///
/// # Errors
///
/// Returns any fixture setup or unexpected operation error.
///
/// # Panics
///
/// Panics if a denied change succeeds or a change affects the wrong quote.
#[tokio::test]
async fn mutations_validate_confirmation_and_the_saved_version() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let app = application(&dir)?;
  save(&app, OWNER, "Alpha", "first").await?;
  save(&app, OWNER, "Zebra", "last").await?;
  let page = app
    .open_quote_page(OWNER)
    .await?
    .context("missing quote page")?;
  let context_delete = app
    .quote_message_form(OWNER, "first", QuoteMessageAction::Delete)
    .await?;
  assert!(matches!(&context_delete.kind, QuoteFormKind::Delete(name) if name.as_str() == "Alpha"));
  denied(
    app
      .submit_quote_form(OWNER, &context_delete.token, "cancel")
      .await,
    QuoteProblem::Confirmation,
  );
  let rename = app.quote_page_form(OWNER, &page.token, QuotePageAction::Rename)?;
  assert!(matches!(&rename.kind, QuoteFormKind::Rename(name) if name.as_str() == "Alpha"));
  denied(
    app.submit_quote_form(OWNER, &rename.token, "Zebra").await,
    QuoteProblem::DuplicateName,
  );
  let rename = app.quote_page_form(OWNER, &page.token, QuotePageAction::Rename)?;
  denied(
    app.submit_quote_form(OWNER, &rename.token, " ").await,
    QuoteProblem::Name,
  );
  let stale = app.quote_page_form(OWNER, &page.token, QuotePageAction::Delete)?;
  let rename = app.quote_page_form(OWNER, &page.token, QuotePageAction::Rename)?;
  assert_eq!(
    app.submit_quote_form(OWNER, &rename.token, "Fresh").await?,
    QuoteChange::Renamed(QuoteName::from_str("Fresh")?)
  );
  denied(
    app.submit_quote_form(OWNER, &stale.token, "DELETE").await,
    QuoteProblem::Stale,
  );
  let page = app
    .move_quote_page(OWNER, &page.token, PageMove::Refresh)
    .await?
    .context("missing refreshed page")?;
  let delete = app.quote_page_form(OWNER, &page.token, QuotePageAction::Delete)?;
  assert_eq!(
    app
      .submit_quote_form(OWNER, &delete.token, "delete")
      .await?,
    QuoteChange::Deleted
  );
  let delete = app
    .quote_message_form(OWNER, "last", QuoteMessageAction::Delete)
    .await?;
  assert_eq!(
    app
      .submit_quote_form(OWNER, &delete.token, "DELETE")
      .await?,
    QuoteChange::Deleted
  );
  assert!(
    app
      .move_quote_page(OWNER, &page.token, PageMove::Refresh)
      .await?
      .is_none()
  );
  Ok(())
}

/// Checks that rejected input keeps a form usable until a valid submission spends it.
///
/// # Errors
/// Returns any fixture setup or unexpected operation error.
///
/// # Panics
/// Panics if an observed outcome differs from the expected one.
#[tokio::test]
async fn rejected_input_keeps_the_form_usable_until_it_commits() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let app = application(&dir)?;
  save(&app, OWNER, "Taken", "first").await?;
  let form = app
    .quote_message_form(OWNER, "second", QuoteMessageAction::Save)
    .await?;
  denied(
    app.submit_quote_form(OWNER, &form.token, " ").await,
    QuoteProblem::Name,
  );
  denied(
    app.submit_quote_form(OWNER, &form.token, "taken").await,
    QuoteProblem::DuplicateName,
  );
  denied(
    app.reopen_quote_form(OTHER, &form.token),
    QuoteProblem::Owner,
  );
  let reopened = app.reopen_quote_form(OWNER, &form.token)?;
  assert_eq!(reopened.token, form.token);
  assert!(matches!(reopened.kind, QuoteFormKind::Save));
  assert_eq!(
    app.submit_quote_form(OWNER, &form.token, "Fresh").await?,
    QuoteChange::Saved(QuoteName::from_str("Fresh")?)
  );
  denied(
    app.submit_quote_form(OWNER, &form.token, "Other").await,
    QuoteProblem::Stale,
  );
  denied(
    app.reopen_quote_form(OWNER, &form.token),
    QuoteProblem::Stale,
  );

  let delete = app
    .quote_message_form(OWNER, "first", QuoteMessageAction::Delete)
    .await?;
  denied(
    app.submit_quote_form(OWNER, &delete.token, "yes").await,
    QuoteProblem::Confirmation,
  );
  assert!(matches!(
    app.reopen_quote_form(OWNER, &delete.token)?.kind,
    QuoteFormKind::Delete(name) if name.as_str() == "Taken"
  ));
  assert_eq!(
    app
      .submit_quote_form(OWNER, &delete.token, "Delete")
      .await?,
    QuoteChange::Deleted
  );

  // A failure that new input cannot fix spends the form.
  let page = app
    .open_quote_page(OWNER)
    .await?
    .context("missing quote page")?;
  let stale = app.quote_page_form(OWNER, &page.token, QuotePageAction::Delete)?;
  let rename = app.quote_page_form(OWNER, &page.token, QuotePageAction::Rename)?;
  app
    .submit_quote_form(OWNER, &rename.token, "Renamed")
    .await?;
  denied(
    app.submit_quote_form(OWNER, &stale.token, "delete").await,
    QuoteProblem::Stale,
  );
  denied(
    app.reopen_quote_form(OWNER, &stale.token),
    QuoteProblem::Stale,
  );
  Ok(())
}

/// Advances the clock past the two deadlines and checks that expired slots can be reused.
///
/// # Errors
/// Returns any fixture setup or unexpected operation error.
///
/// # Panics
/// Panics if an observed outcome differs from the expected one.
#[tokio::test(start_paused = true)]
async fn forms_and_pages_have_independent_expiry_and_capacity() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let app = application(&dir)?;
  save(&app, OWNER, "Alpha", "first").await?;
  let page = app.open_quote_page(OWNER).await?.context("missing page")?;
  let pending = app
    .quote_message_form(OWNER, "second", QuoteMessageAction::Save)
    .await?;
  tokio::time::advance(FORM_LIFETIME).await;
  denied(
    app.submit_quote_form(OWNER, &pending.token, "Second").await,
    QuoteProblem::Stale,
  );
  app.quote_page_form(OWNER, &page.token, QuotePageAction::Delete)?;
  tokio::time::advance(PAGE_LIFETIME.saturating_sub(FORM_LIFETIME)).await;
  denied(
    app.quote_page_form(OWNER, &page.token, QuotePageAction::Delete),
    QuoteProblem::Stale,
  );
  denied(
    app
      .move_quote_page(OWNER, &page.token, PageMove::Refresh)
      .await,
    QuoteProblem::Stale,
  );
  denied(
    app.personal_quote(OWNER, "Second").await,
    QuoteProblem::Missing,
  );

  let pending = Pending::Save(QuoteText::from_str("pending")?);
  for _ in 0..MAX_OWNER_TICKETS {
    app.issue_quote_form(OWNER, pending.clone())?;
  }
  denied(
    app.issue_quote_form(OWNER, pending.clone()),
    QuoteProblem::Busy,
  );
  app.issue_quote_form(OTHER, pending.clone())?;
  tokio::time::advance(FORM_LIFETIME).await;
  app.issue_quote_form(OWNER, pending)?;
  Ok(())
}

/// Checks account isolation and one-for-one rotation when the page pool is full.
///
/// # Errors
///
/// Returns any fixture setup or unexpected operation error.
///
/// # Panics
///
/// Panics if capacity, ownership, or rotation rules fail.
#[tokio::test]
async fn an_owner_limit_leaves_room_for_others_and_full_pools_can_still_rotate() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let app = application(&dir)?;
  save(&app, OWNER, "Alpha", "first").await?;
  let current = app
    .open_quote_page(OWNER)
    .await?
    .context("missing current page")?;
  let selection = Selection {
    index: 0,
    version: current.page.item.version,
  };
  for _ in 1..MAX_OWNER_TICKETS {
    app
      .quote_controls
      .pages
      .issue(OWNER, selection.clone(), PAGE_LIFETIME)
      .map_err(QuoteProblem::from)?;
  }
  denied(app.open_quote_page(OWNER).await, QuoteProblem::Busy);
  for id in (2..).take(MAX_TICKETS - MAX_OWNER_TICKETS) {
    let other = NonZeroU64::new(id).context("expected positive owner ID")?;
    app
      .quote_controls
      .pages
      .issue(other, selection.clone(), PAGE_LIFETIME)
      .map_err(QuoteProblem::from)?;
  }
  assert_eq!(
    app
      .quote_controls
      .pages
      .issue(OTHER, selection, PAGE_LIFETIME),
    Err(TicketProblem::Busy)
  );
  let (left, right) = tokio::join!(
    app.move_quote_page(OWNER, &current.token, PageMove::Refresh),
    app.move_quote_page(OWNER, &current.token, PageMove::Refresh),
  );
  let (page, denied_request) = match (left, right) {
    (Ok(page), Err(error)) | (Err(error), Ok(page)) => (page, error),
    results => bail!("expected only one page transition, got {results:?}"),
  };
  assert_eq!(denied_request.downcast_ref(), Some(&QuoteProblem::Stale));
  let replacement = page.context("missing replacement page")?;
  app.quote_page_form(OWNER, &replacement.token, QuotePageAction::Rename)?;
  Ok(())
}

/// Exercises unexpected database errors and blocking-worker failures before sending a reply.
///
/// # Errors
///
/// Returns any fixture setup error.
///
/// # Panics
///
/// Panics if an unexpected failure is swallowed or returned as a user error.
#[tokio::test]
async fn propagates_database_failures_and_reports_interrupted_workers() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let store = Arc::new(Store::open(&dir.path().join("quotes.redb"))?);
  let app = Application::new(
    botge_domain::providers::Providers::default(),
    Arc::clone(&store),
  )?;
  let pending = app
    .quote_message_form(OWNER, "message", QuoteMessageAction::Save)
    .await?;
  save(&app, OWNER, "Existing", "saved text").await?;
  let page = app.open_quote_page(OWNER).await?.context("missing page")?;
  store.invalidate_table("personal_quotes")?;
  let errors = [
    app.personal_quote(OWNER, "saved").await.err(),
    app.quote_names(OWNER, "").await.err(),
    app.open_quote_page(OWNER).await.err(),
    app
      .move_quote_page(OWNER, &page.token, PageMove::Refresh)
      .await
      .err(),
    app
      .quote_message_form(OWNER, "message", QuoteMessageAction::Delete)
      .await
      .err(),
    app
      .submit_quote_form(OWNER, &pending.token, "Saved")
      .await
      .err(),
  ];
  for error in errors {
    let cause = error.context("expected quote storage error")?;
    assert!(cause.downcast_ref::<QuoteProblem>().is_none());
  }
  app.quote_page_form(OWNER, &page.token, QuotePageAction::Delete)?;

  let fixture = || {
    Application::new(
      botge_domain::providers::Providers::default(),
      Arc::new(Store::panic_read_fixture()?),
    )
  };
  let app = fixture()?;
  let pending = app.issue_quote_form(OWNER, Pending::Save("text".parse()?))?;
  let errors = [
    fixture()?.personal_quote(OWNER, "saved").await.err(),
    fixture()?.quote_names(OWNER, "").await.err(),
    fixture()?.open_quote_page(OWNER).await.err(),
    fixture()?
      .quote_message_form(OWNER, "message", QuoteMessageAction::Delete)
      .await
      .err(),
    app
      .submit_quote_form(OWNER, &pending.token, "Saved")
      .await
      .err(),
  ];
  for error in errors {
    let cause = error.context("expected quote worker error")?;
    assert!(
      cause
        .downcast_ref::<tokio::task::JoinError>()
        .is_some_and(tokio::task::JoinError::is_panic)
    );
  }
  Ok(())
}
