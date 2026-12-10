//! Coordinates saved quotes, private browsing, and one-use mutation forms.

use std::{num::NonZeroU64, str::FromStr as _, sync::Arc, time::Duration};

use anyhow::{Result, bail, ensure};

use botge_domain::quotes::{Quote, QuoteName, QuoteProblem, QuoteText, QuoteVersion};

use crate::{
  Application,
  paging::{Page, PageMove},
  tickets::{PersonalTickets, TicketProblem},
};

/// An inactive browser's controls expire after five minutes.
const PAGE_LIFETIME: Duration = Duration::from_mins(5);
/// The user has two minutes to submit a mutation form.
const FORM_LIFETIME: Duration = Duration::from_mins(2);

impl From<TicketProblem> for QuoteProblem {
  fn from(problem: TicketProblem) -> Self {
    match problem {
      TicketProblem::Busy => Self::Busy,
      TicketProblem::Stale => Self::Stale,
      TicketProblem::Owner => Self::Owner,
    }
  }
}

/// A command requesting a form for the selected message.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum QuoteMessageAction {
  /// Save the selected message's text.
  Save,
  /// Delete the caller's quote with matching text.
  Delete,
}

/// A mutation requested for the quote on the current page.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum QuotePageAction {
  /// Ask for a replacement name.
  Rename,
  /// Ask for confirmation before deleting.
  Delete,
}

/// The input and labels required for a pending quote mutation.
#[derive(Debug)]
pub enum QuoteFormKind {
  /// Ask for a name for the selected message.
  Save,
  /// Ask for a replacement name for a stored quote.
  Rename(QuoteName),
  /// Ask for deletion confirmation for a stored quote.
  Delete(QuoteName),
}

/// A form and the opaque token required for submission.
#[derive(Debug)]
pub struct QuoteForm {
  /// The one-use control token.
  pub token: String,
  /// The data needed to show the form.
  pub kind: QuoteFormKind,
}

/// A browsable quote and the token shared by that page's controls.
#[derive(Debug)]
pub struct QuotePage {
  /// The current quote and its position in the list.
  pub page: Page<Quote>,
  /// The owner-bound control token.
  pub token: String,
}

/// A successfully committed quote mutation.
#[derive(Debug, Eq, PartialEq)]
pub enum QuoteChange {
  /// A quote was saved under this name.
  Saved(QuoteName),
  /// The quote was renamed to this name.
  Renamed(QuoteName),
  /// The quote was removed.
  Deleted,
}

#[derive(Clone, Debug)]
struct Selection {
  version: QuoteVersion,
  index: usize,
}

impl Selection {
  /// Retains only the index and revision required to use a page's controls.
  fn from_page(page: &Page<Quote>) -> Self {
    Self {
      version: page.item.version.clone(),
      index: page.index,
    }
  }
}

#[derive(Clone, Debug)]
enum Pending {
  Save(QuoteText),
  Rename(QuoteVersion),
  Delete(QuoteVersion),
}

#[derive(Debug, Default)]
pub(crate) struct QuoteControls {
  pages: PersonalTickets<Selection>,
  forms: PersonalTickets<Pending>,
}

impl Application {
  /// Reads one quote belonging to the Discord user making the request.
  ///
  /// # Errors
  ///
  /// Returns an error if the name is invalid or missing, or the storage task fails.
  pub async fn personal_quote(&self, owner: NonZeroU64, name: &str) -> Result<Quote> {
    let name = QuoteName::from_str(name)?;
    let store = Arc::clone(&self.store);
    tokio::task::spawn_blocking(move || {
      store
        .quote(owner, &name)?
        .ok_or_else(|| QuoteProblem::Missing.into())
    })
    .await?
  }

  /// Lists matching names from the caller's collection in the same stable order as browsing.
  ///
  /// # Errors
  ///
  /// Returns an error if the storage task fails.
  pub async fn quote_names(&self, owner: NonZeroU64, query: &str) -> Result<Vec<QuoteName>> {
    let query = query.trim().to_lowercase();
    let store = Arc::clone(&self.store);
    tokio::task::spawn_blocking(move || {
      let quotes = store.quotes(owner)?;
      Ok(
        quotes
          .into_iter()
          .map(|quote| quote.version.name)
          .filter(|name| name.key().contains(&query))
          .collect(),
      )
    })
    .await?
  }

  /// Opens the private quote browser at the beginning of the caller's collection.
  ///
  /// # Errors
  ///
  /// Returns an error if the storage task fails or no control can be issued.
  pub async fn open_quote_page(&self, owner: NonZeroU64) -> Result<Option<QuotePage>> {
    let Some(page) = self.read_quote_page(owner, 0).await? else {
      return Ok(None);
    };
    let token = self
      .quote_controls
      .pages
      .issue(owner, Selection::from_page(&page), PAGE_LIFETIME)
      .map_err(QuoteProblem::from)?;
    Ok(Some(QuotePage { page, token }))
  }

  /// Reads the requested page, then atomically replaces the previous page's controls.
  ///
  /// # Errors
  ///
  /// Returns an error if the controls are expired, stale or owned by someone else,
  /// the storage task fails, or another request replaces the controls first.
  pub async fn move_quote_page(
    &self,
    owner: NonZeroU64,
    token: &str,
    movement: PageMove,
  ) -> Result<Option<QuotePage>> {
    let selection = self
      .quote_controls
      .pages
      .read(owner, token)
      .map_err(QuoteProblem::from)?;
    let page = self
      .read_quote_page(owner, movement.apply(selection.index))
      .await?;
    let token = self
      .quote_controls
      .pages
      .rotate(
        owner,
        token,
        page.as_ref().map(Selection::from_page),
        PAGE_LIFETIME,
      )
      .map_err(QuoteProblem::from)?;
    Ok(
      page
        .zip(token)
        .map(|(page, token)| QuotePage { page, token }),
    )
  }

  /// Opens a form for a quote matching the selected message's text.
  ///
  /// # Errors
  ///
  /// Returns an error for invalid text, a duplicate save, a missing deletion target,
  /// a storage task failure, or unavailable controls.
  pub async fn quote_message_form(
    &self,
    owner: NonZeroU64,
    raw_text: &str,
    action: QuoteMessageAction,
  ) -> Result<QuoteForm> {
    let text = QuoteText::from_str(raw_text)?;
    let store = Arc::clone(&self.store);
    let (text, version) = tokio::task::spawn_blocking(move || {
      let version = store.quote_with_text(owner, &text)?;
      Ok::<_, anyhow::Error>((text, version))
    })
    .await??;
    let pending = match action {
      QuoteMessageAction::Save => {
        ensure!(version.is_none(), QuoteProblem::DuplicateText);
        Pending::Save(text)
      }
      QuoteMessageAction::Delete => Pending::Delete(version.ok_or(QuoteProblem::Missing)?),
    };
    self.issue_quote_form(owner, pending)
  }

  /// Opens a form for the exact quote version displayed by the caller's control.
  ///
  /// # Errors
  ///
  /// Returns an error if the page cannot be read or a form control cannot be issued.
  pub fn quote_page_form(
    &self,
    owner: NonZeroU64,
    token: &str,
    action: QuotePageAction,
  ) -> Result<QuoteForm> {
    let selection = self
      .quote_controls
      .pages
      .read(owner, token)
      .map_err(QuoteProblem::from)?;
    let pending = match action {
      QuotePageAction::Rename => Pending::Rename(selection.version),
      QuotePageAction::Delete => Pending::Delete(selection.version),
    };
    self.issue_quote_form(owner, pending)
  }

  /// Rechecks ownership and commits a one-use quote form on a blocking worker.
  ///
  /// The form is spent only once the change commits or fails for a reason other than the
  /// input. An invalid or taken name, or a wrong confirmation, leaves it usable, so
  /// [`Application::reopen_quote_form`] can show it again until it expires. The storage
  /// version checks keep a form from applying twice.
  ///
  /// # Errors
  ///
  /// Returns an error if the form was invalid, expired, stale, or issued to someone else,
  /// the requested change was denied, or the storage task failed.
  pub async fn submit_quote_form(
    &self,
    owner: NonZeroU64,
    token: &str,
    input: &str,
  ) -> Result<QuoteChange> {
    let pending = self
      .quote_controls
      .forms
      .read(owner, token)
      .map_err(QuoteProblem::from)?;
    let input = input.to_owned();
    let store = Arc::clone(&self.store);
    let result = tokio::task::spawn_blocking(move || match pending {
      Pending::Save(text) => {
        let name = QuoteName::from_str(input.as_str())?;
        store.save_quote(owner, &name, &text)?;
        Ok(QuoteChange::Saved(name))
      }
      Pending::Rename(version) => {
        let name = QuoteName::from_str(input.as_str())?;
        store.rename_quote(owner, &version, &name)?;
        Ok(QuoteChange::Renamed(name))
      }
      Pending::Delete(version) => {
        ensure!(
          input.trim().eq_ignore_ascii_case("delete"),
          QuoteProblem::Confirmation
        );
        store.delete_quote(owner, &version)?;
        Ok(QuoteChange::Deleted)
      }
    })
    .await?;
    let retryable = result
      .as_ref()
      .err()
      .and_then(|error| error.downcast_ref())
      .is_some_and(|problem| {
        matches!(
          problem,
          QuoteProblem::Name | QuoteProblem::DuplicateName | QuoteProblem::Confirmation
        )
      });
    if !retryable {
      // Already spent or expired by now is fine: the outcome is reported either way.
      let _spent = self.quote_controls.forms.redeem(owner, token);
    }
    match result {
      Err(error) if error.downcast_ref() == Some(&QuoteProblem::Missing) => {
        bail!(QuoteProblem::Stale)
      }
      other => other,
    }
  }

  /// Shows an unspent form again after its input was rejected.
  ///
  /// # Errors
  ///
  /// Returns an error if the form is unknown, expired, spent, or issued to someone else.
  pub fn reopen_quote_form(&self, owner: NonZeroU64, token: &str) -> Result<QuoteForm> {
    let pending = self
      .quote_controls
      .forms
      .read(owner, token)
      .map_err(QuoteProblem::from)?;
    Ok(QuoteForm {
      token: token.to_owned(),
      kind: form_kind(&pending),
    })
  }

  /// Selects a page from one database snapshot without changing the caller's controls.
  ///
  /// # Errors
  ///
  /// Returns an error if the database task fails.
  async fn read_quote_page(&self, owner: NonZeroU64, index: usize) -> Result<Option<Page<Quote>>> {
    let store = Arc::clone(&self.store);
    tokio::task::spawn_blocking(move || Ok(Page::at(store.quotes(owner)?.into_iter(), index)))
      .await?
  }

  /// Records the operation and prepares the public form fields.
  ///
  /// # Errors
  ///
  /// Returns an error if the form control pool is full.
  fn issue_quote_form(&self, owner: NonZeroU64, pending: Pending) -> Result<QuoteForm> {
    let kind = form_kind(&pending);
    let token = self
      .quote_controls
      .forms
      .issue(owner, pending, FORM_LIFETIME)
      .map_err(QuoteProblem::from)?;
    Ok(QuoteForm { token, kind })
  }
}

/// The data a client needs to show the form for `pending`.
fn form_kind(pending: &Pending) -> QuoteFormKind {
  match pending {
    Pending::Save(_) => QuoteFormKind::Save,
    Pending::Rename(version) => QuoteFormKind::Rename(version.name.clone()),
    Pending::Delete(version) => QuoteFormKind::Delete(version.name.clone()),
  }
}

#[cfg(test)]
mod tests;
