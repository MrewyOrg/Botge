//! Coordinates private stack libraries, preview drafts, and revision-bound Discord controls.

use std::{num::NonZeroU64, sync::Arc, time::Duration};

use anyhow::{Context as _, Result, bail};
use botge_domain::stacks::{
  MAX_EDITOR_TEXT, MAX_STACK_NAME, SavedStack, StackName, StackProblem, StackRecipe, StackScope,
  StackVersion,
};
use botge_emotes::rendering::Image;
use url::Url;

use crate::{
  Application, Composition,
  paging::{Page, PageMove},
  tickets::{PersonalTickets, TicketProblem},
};

mod render;

/// Time a member can interact with a browser page or a preview.
const VIEW_LIFETIME: Duration = Duration::from_mins(5);
/// Time a member can submit an editor or confirm a deletion.
const FORM_LIFETIME: Duration = Duration::from_mins(2);

impl From<TicketProblem> for StackProblem {
  fn from(problem: TicketProblem) -> Self {
    match problem {
      TicketProblem::Busy => Self::Busy,
      TicketProblem::Stale | TicketProblem::Owner => Self::Stale,
    }
  }
}

/// Text shown in the stack editor and submitted for catalog resolution.
#[derive(Clone, Debug, Default)]
pub struct StackFields {
  /// Display name for the stack.
  pub name: String,
  /// One catalog emote per nonempty line.
  pub layers: String,
  /// Provider variant scale, or blank for the default.
  pub scale: String,
  /// Overlay fit, or blank for the default.
  pub fit: String,
}

impl StackFields {
  /// Applies Discord field bounds before retaining submitted text in a grant.
  ///
  /// # Errors
  ///
  /// Returns a stack problem identifying the oversized field.
  fn check_lengths(&self) -> Result<(), StackProblem> {
    for (value, limit, problem) in [
      (self.name.as_str(), MAX_STACK_NAME, StackProblem::Name),
      (&self.layers, MAX_EDITOR_TEXT, StackProblem::EditorText),
      (&self.scale, 1, StackProblem::Scale),
      (&self.fit, 7, StackProblem::Fit),
    ] {
      let limit = usize::from(limit);
      if value.len() > limit * 3 || value.encode_utf16().count() > limit {
        return Err(problem);
      }
    }
    Ok(())
  }
}

impl From<&SavedStack> for StackFields {
  fn from(stack: &SavedStack) -> Self {
    let mut layers = String::new();
    for (index, layer) in stack.recipe.layers().iter().enumerate() {
      if index != 0 {
        layers.push('\n');
      }
      layers.push_str("7tv:");
      layers.push_str(&layer.id);
    }
    Self {
      name: stack.version.name.as_str().to_owned(),
      layers,
      scale: stack.recipe.scale().to_string(),
      fit: stack.recipe.fit().as_str().to_owned(),
    }
  }
}

/// An editor's initial values and the control needed to submit it.
#[derive(Debug)]
pub struct StackEditor {
  /// Opaque form token bound to the member and server.
  pub token: String,
  /// Initial values to present in the modal.
  pub fields: StackFields,
}

/// A rendered draft or a user-facing reason that preview could not complete.
#[derive(Debug)]
pub struct StackPreview {
  /// Attachment or explanation to present in the private preview.
  pub output: Composition,
  /// Draft token used for reopening the editor, and for saving an image preview.
  pub token: String,
}

/// Reports whether a preview was saved or returned to the editor for correction.
#[derive(Debug)]
pub enum StackSave {
  /// The database committed a new revision.
  Saved(StackVersion),
  /// The write failed and the submitted fields can be edited again.
  Retry {
    /// Reason for the failure, to be sanitized by the adapter.
    error: anyhow::Error,
    /// Replacement draft token restricted to opening the editor.
    token: String,
  },
}

/// One entry in a private browse session with its current navigation token.
#[derive(Debug)]
pub struct StackPage {
  /// Selected recipe and its position in the library.
  pub page: Page<SavedStack>,
  /// Opaque control token for this page.
  pub token: String,
}

/// A private confirmation for deleting an exact stack revision.
#[derive(Debug)]
pub struct StackDeletion {
  /// Display name shown in the confirmation prompt.
  pub name: StackName,
  /// Opaque token for confirming or canceling the deletion.
  pub token: String,
}

#[derive(Clone, Debug)]
struct Prepared {
  name: StackName,
  recipe: StackRecipe,
}

struct RenderedDraft {
  image: Image,
  prepared: Prepared,
}

#[derive(Clone, Debug)]
struct Draft {
  previous: Option<StackVersion>,
  fields: StackFields,
  prepared: Option<Prepared>,
}

#[derive(Clone, Debug)]
struct Selection {
  index: usize,
  stack: SavedStack,
}

impl From<&Page<SavedStack>> for Selection {
  fn from(page: &Page<SavedStack>) -> Self {
    Self {
      index: page.index,
      stack: page.item.clone(),
    }
  }
}

#[derive(Clone, Debug)]
enum Control {
  Page(Selection),
  Form {
    previous: Option<StackVersion>,
    draft: Option<String>,
  },
  Draft(Draft),
  Delete(StackVersion),
}

impl Control {
  /// Chooses the lifetime for the interaction displayed to the member.
  const fn lifetime(&self) -> Duration {
    match self {
      Self::Page(_) | Self::Draft(_) => VIEW_LIFETIME,
      Self::Form { .. } | Self::Delete(_) => FORM_LIFETIME,
    }
  }
}

#[derive(Debug, Default)]
pub(crate) struct StackControls(PersonalTickets<(NonZeroU64, Control)>);

impl StackControls {
  /// Creates an opaque control bound to the requester's library.
  ///
  /// # Errors
  ///
  /// Returns a stack problem if no control slot is available.
  fn issue(&self, scope: StackScope, state: Control) -> Result<String, StackProblem> {
    let lifetime = state.lifetime();
    self
      .0
      .issue(scope.owner, (scope.guild, state), lifetime)
      .map_err(Into::into)
  }

  /// Reads the state without allowing another user or server to inspect it.
  ///
  /// # Errors
  ///
  /// Returns a stale control problem for a foreign, expired, or consumed control.
  fn read(&self, scope: StackScope, token: &str) -> Result<Control, StackProblem> {
    let (guild, state) = self.0.read(scope.owner, token)?;
    if guild != scope.guild {
      return Err(StackProblem::Stale);
    }
    Ok(state)
  }

  /// Replaces or consumes a control after its scope and action have been checked.
  ///
  /// # Errors
  ///
  /// Returns a stale control problem if another valid request already retired it.
  fn rotate(
    &self,
    scope: StackScope,
    token: &str,
    next: Option<Control>,
  ) -> Result<Option<String>, StackProblem> {
    let lifetime = next.as_ref().map_or(Duration::ZERO, Control::lifetime);
    self
      .0
      .rotate_when(
        scope.owner,
        token,
        next.map(|state| (scope.guild, state)),
        lifetime,
        |(guild, _)| *guild == scope.guild,
      )
      .map_err(Into::into)
  }

  /// Consumes a checked control without replacing it.
  ///
  /// # Errors
  ///
  /// Returns a stale control problem if the control can no longer be redeemed.
  fn consume(&self, scope: StackScope, token: &str) -> Result<(), StackProblem> {
    self.rotate(scope, token, None).map(drop)
  }

  /// Issues a correction form while keeping the source draft available through its deadline.
  ///
  /// # Errors
  ///
  /// Returns a stack problem if the draft cannot be used or the controls are at capacity.
  fn edit_draft(&self, scope: StackScope, source: &str) -> Result<StackEditor, StackProblem> {
    let (token, fields) =
      self
        .0
        .issue_derived(scope.owner, source, FORM_LIFETIME, |(guild, state)| {
          let Control::Draft(draft) = state else {
            return None;
          };
          if *guild != scope.guild {
            return None;
          }
          let form = Control::Form {
            previous: draft.previous.clone(),
            draft: Some(source.to_owned()),
          };
          Some(((*guild, form), draft.fields.clone()))
        })?;
    Ok(StackEditor { token, fields })
  }
}

impl Application {
  /// Starts a blank editor in the caller's private library.
  ///
  /// # Errors
  ///
  /// Returns a stack problem when the active controls are at capacity.
  pub fn open_stack_editor(&self, scope: StackScope) -> Result<StackEditor> {
    let token = self.stack_controls.issue(
      scope,
      Control::Form {
        previous: None,
        draft: None,
      },
    )?;
    Ok(StackEditor {
      token,
      fields: StackFields::default(),
    })
  }

  /// Opens an editor for the stack displayed in the caller's browser.
  ///
  /// # Errors
  ///
  /// Returns a stack problem for a stale control or an exhausted control pool.
  pub fn edit_stack_on_page(&self, scope: StackScope, token: &str) -> Result<StackEditor> {
    let Control::Page(selection) = self.stack_controls.read(scope, token)? else {
      bail!(StackProblem::Stale);
    };
    let fields = StackFields::from(&selection.stack);
    let token = self.stack_controls.issue(
      scope,
      Control::Form {
        previous: Some(selection.stack.version),
        draft: None,
      },
    )?;
    Ok(StackEditor { token, fields })
  }

  /// Reopens a submitted draft while keeping the preview usable if the editor is dismissed.
  ///
  /// # Errors
  ///
  /// Returns a stack problem for a stale, foreign, or unsuitable control.
  pub fn edit_stack_draft(&self, scope: StackScope, token: &str) -> Result<StackEditor> {
    self
      .stack_controls
      .edit_draft(scope, token)
      .map_err(Into::into)
  }

  /// Consumes the editor and builds a preview, preserving bounded inputs for correction.
  ///
  /// # Errors
  ///
  /// Returns a stack problem for an invalid control, oversized input, or exhausted controls.
  /// Catalog and rendering errors are presented privately in the preview.
  pub async fn preview_stack(
    &self,
    scope: StackScope,
    token: &str,
    fields: StackFields,
    cache: Option<&Url>,
    attachment_limit: usize,
  ) -> Result<StackPreview> {
    let Control::Form { previous, draft } = self.stack_controls.read(scope, token)? else {
      bail!(StackProblem::Stale);
    };
    fields.check_lengths()?;
    self.stack_controls.consume(scope, token)?;
    if let Some(draft) = draft {
      self.stack_controls.consume(scope, &draft)?;
    }
    let (output, prepared) = match self
      .render_stack_draft(scope, &fields, cache, attachment_limit)
      .await
    {
      Composition::Image(RenderedDraft { image, prepared }) => {
        (Composition::Image(image), Some(prepared))
      }
      Composition::Text(text) => (Composition::Text(text), None),
    };
    let token = self.stack_controls.issue(
      scope,
      Control::Draft(Draft {
        previous,
        fields,
        prepared,
      }),
    )?;
    Ok(StackPreview { output, token })
  }

  /// Commits only a rendered draft after checking the current catalog and saved revision.
  ///
  /// # Errors
  ///
  /// Returns a stale problem for an unpreviewed or expired draft or an outdated saved revision.
  /// A catalog or storage failure is returned with an edit-only retry control.
  pub async fn save_stack_draft(&self, scope: StackScope, token: &str) -> Result<StackSave> {
    let Control::Draft(mut draft) = self.stack_controls.read(scope, token)? else {
      bail!(StackProblem::Stale);
    };
    let prepared = draft.prepared.take().context(StackProblem::Stale)?;
    let previous = draft.previous.clone();
    let retry = self
      .stack_controls
      .rotate(scope, token, Some(Control::Draft(draft)))?
      .context(StackProblem::Stale)?;
    match self.commit_stack_preview(scope, previous, prepared).await {
      Ok(version) => {
        let _expired = self.stack_controls.consume(scope, &retry);
        Ok(StackSave::Saved(version))
      }
      Err(error) if error.downcast_ref() == Some(&StackProblem::Stale) => {
        let _expired = self.stack_controls.consume(scope, &retry);
        Err(error)
      }
      Err(error) => Ok(StackSave::Retry {
        error,
        token: retry,
      }),
    }
  }

  /// Rechecks the enabled catalog, then commits or replaces the selected revision.
  ///
  /// # Errors
  ///
  /// Returns a catalog, storage, or stack validation error if the save is rejected.
  async fn commit_stack_preview(
    &self,
    scope: StackScope,
    previous: Option<StackVersion>,
    prepared: Prepared,
  ) -> Result<StackVersion> {
    self.check_stack_emotes(scope, &prepared.recipe).await?;
    let store = Arc::clone(&self.store);
    tokio::task::spawn_blocking(move || {
      store.save_stack(scope, previous.as_ref(), &prepared.name, &prepared.recipe)
    })
    .await?
  }

  /// Opens the private browser at the first stack in normalized name order.
  ///
  /// # Errors
  ///
  /// Returns an error if the collection cannot be read or a control cannot be issued.
  pub async fn open_stack_page(&self, scope: StackScope) -> Result<Option<StackPage>> {
    let Some(page) = self.read_stack_page(scope, 0).await? else {
      return Ok(None);
    };
    let token = self
      .stack_controls
      .issue(scope, Control::Page(Selection::from(&page)))?;
    Ok(Some(StackPage { page, token }))
  }

  /// Navigates a stack browser and invalidates the prior page's controls.
  ///
  /// # Errors
  ///
  /// Returns an error if the collection cannot be read or the control is stale.
  pub async fn move_stack_page(
    &self,
    scope: StackScope,
    token: &str,
    movement: PageMove,
  ) -> Result<Option<StackPage>> {
    let Control::Page(selection) = self.stack_controls.read(scope, token)? else {
      bail!(StackProblem::Stale);
    };
    let page = self
      .read_stack_page(scope, movement.apply(selection.index))
      .await?;
    let replacement = page
      .as_ref()
      .map(|page| Control::Page(Selection::from(page)));
    let token = self.stack_controls.rotate(scope, token, replacement)?;
    Ok(
      page
        .zip(token)
        .map(|(page, token)| StackPage { page, token }),
    )
  }

  /// Requests confirmation for the precise revision displayed in the browser.
  ///
  /// # Errors
  ///
  /// Returns a stack problem for invalid controls or an exhausted control pool.
  pub fn open_stack_deletion(&self, scope: StackScope, token: &str) -> Result<StackDeletion> {
    let Control::Page(selection) = self.stack_controls.read(scope, token)? else {
      bail!(StackProblem::Stale);
    };
    let name = selection.stack.version.name.clone();
    let token = self
      .stack_controls
      .issue(scope, Control::Delete(selection.stack.version))?;
    Ok(StackDeletion { name, token })
  }

  /// Cancels the deletion and invalidates its confirmation token.
  ///
  /// # Errors
  ///
  /// Returns a stack problem if the deletion control is stale or foreign.
  pub fn cancel_stack_deletion(&self, scope: StackScope, token: &str) -> Result<()> {
    self.take_stack_deletion(scope, token).map(drop)
  }

  /// Deletes the confirmed version from the caller's library.
  ///
  /// # Errors
  ///
  /// Returns a stack problem if the confirmation or revision is stale, or a storage error.
  pub async fn confirm_stack_deletion(&self, scope: StackScope, token: &str) -> Result<()> {
    let version = self.take_stack_deletion(scope, token)?;
    let store = Arc::clone(&self.store);
    tokio::task::spawn_blocking(move || store.delete_stack(scope, &version)).await?
  }

  /// Lists up to Discord's autocomplete limit of matching names in the caller's library.
  ///
  /// # Errors
  ///
  /// Returns a storage or blocking task error.
  pub async fn stack_names(&self, scope: StackScope, query: &str) -> Result<Vec<StackName>> {
    /// Maximum choices accepted by one Discord autocomplete response.
    const MAX_CHOICES: usize = 25;

    let query = query.trim().to_ascii_lowercase();
    let store = Arc::clone(&self.store);
    tokio::task::spawn_blocking(move || {
      Ok(
        store
          .stacks(scope)?
          .into_iter()
          .map(|stack| stack.version.name)
          .filter(|name| name.key().contains(&query))
          .take(MAX_CHOICES)
          .collect(),
      )
    })
    .await?
  }

  /// Looks up a private stack by name and renders it from the current server catalog.
  ///
  /// # Errors
  ///
  /// Returns an error if the stack, catalog, or media cannot be loaded, or rendering fails.
  /// A busy renderer or a record without usable media produces a text response.
  pub async fn render_saved_stack(
    &self,
    scope: StackScope,
    name: &str,
    cache: Option<&Url>,
  ) -> Result<Composition> {
    self.render_stack_post(scope, name.parse()?, cache).await
  }

  /// Reads one page and clamps its position to the current collection size.
  ///
  /// # Errors
  ///
  /// Returns an error if the library cannot be read.
  async fn read_stack_page(
    &self,
    scope: StackScope,
    index: usize,
  ) -> Result<Option<Page<SavedStack>>> {
    let store = Arc::clone(&self.store);
    tokio::task::spawn_blocking(move || Ok(Page::at(store.stacks(scope)?.into_iter(), index)))
      .await?
  }

  /// Redeems a single deletion confirmation after checking its action and scope.
  ///
  /// # Errors
  ///
  /// Returns a stack problem if the confirmation cannot be used.
  fn take_stack_deletion(&self, scope: StackScope, token: &str) -> Result<StackVersion> {
    let Control::Delete(version) = self.stack_controls.read(scope, token)? else {
      bail!(StackProblem::Stale);
    };
    self.stack_controls.consume(scope, token)?;
    Ok(version)
  }
}

#[cfg(test)]
mod tests;
