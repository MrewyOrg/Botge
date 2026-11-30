//! Resolves current catalog entries while preserving the layout approved in the preview.

use std::{sync::Arc, time::Instant};

use anyhow::{Context as _, Result};
use botge_domain::{
  emotes::Emote,
  stacks::{
    Placement, StackInput, StackLayer, StackName, StackProblem, StackRecipe, StackScope,
    stack_inputs, stack_scale,
  },
};
use url::Url;

use crate::{Application, COMPOSITION_DEADLINE, Catalog, Composition};

use super::{Prepared, RenderedDraft, StackFields};

impl Application {
  /// Renders a candidate and retains it for save only when the preview fits the upload limit.
  pub(super) async fn render_stack_draft(
    &self,
    scope: StackScope,
    fields: &StackFields,
    cache: Option<&Url>,
    attachment_limit: usize,
  ) -> Composition<RenderedDraft> {
    let attempt = tokio::time::timeout(
      COMPOSITION_DEADLINE,
      self.admit(
        Instant::now(),
        self.prepare_stack_image(scope, fields, cache),
      ),
    )
    .await;
    match attempt {
      Ok(Ok(Composition::Image(draft))) if draft.image.bytes.len() > attachment_limit => {
        Composition::Text("The preview exceeds Discord's upload limit. Try a smaller scale.".into())
      }
      Ok(Ok(output)) => output,
      Ok(Err(error)) => {
        let text = error.downcast_ref::<StackProblem>().map_or_else(
          || {
            tracing::warn!(%error, message = "emote stack preview failed");
            "Could not load or render this stack.".to_owned()
          },
          ToString::to_string,
        );
        Composition::Text(text)
      }
      Err(_elapsed) => Composition::Text("The stack preview timed out. Try again.".into()),
    }
  }

  /// Resolves the editor against one catalog snapshot and renders that selection.
  ///
  /// # Errors
  ///
  /// Returns validation, catalog, or rendering errors.
  async fn prepare_stack_image(
    &self,
    scope: StackScope,
    fields: &StackFields,
    cache: Option<&Url>,
  ) -> Result<Composition<RenderedDraft>> {
    let name = fields.name.parse()?;
    let scale = stack_scale(&fields.scale)?;
    let fit = fields.fit.parse()?;
    let inputs = stack_inputs(&fields.layers)?;
    let catalog = self.catalog(Some(scope.guild)).await?;
    let records = resolve(&catalog, inputs)?;
    let layers = records
      .iter()
      .map(|emote| StackLayer {
        id: emote.id.clone(),
        placement: if emote.overlaying {
          Placement::Overlay
        } else {
          Placement::Base
        },
      })
      .collect();
    let recipe = StackRecipe::new(layers, scale, fit)?;
    match self
      .compose_stack_admitted(&recipe, &records, scope.owner, cache)
      .await?
    {
      Composition::Image(image) => Ok(Composition::Image(RenderedDraft {
        image,
        prepared: Prepared { name, recipe },
      })),
      Composition::Text(text) => Ok(Composition::Text(text)),
    }
  }

  /// Checks that each previewed ID is still in the enabled catalog before a save.
  ///
  /// # Errors
  ///
  /// Returns a catalog error or the position of the first unavailable emote.
  pub(super) async fn check_stack_emotes(
    &self,
    scope: StackScope,
    recipe: &StackRecipe,
  ) -> Result<()> {
    let catalog = self.catalog(Some(scope.guild)).await?;
    drop(replay_records(&catalog, recipe)?);
    Ok(())
  }

  /// Loads the owner's recipe and renders it with current media and saved placement.
  ///
  /// # Errors
  ///
  /// Returns errors from storage, catalog resolution, or rendering.
  pub(super) async fn render_stack_post(
    &self,
    scope: StackScope,
    name: StackName,
    cache: Option<&Url>,
  ) -> Result<Composition> {
    self
      .admit(Instant::now(), async {
        let store = Arc::clone(&self.store);
        let stack = tokio::task::spawn_blocking(move || {
          store.stack(scope, &name)?.context(StackProblem::Missing)
        })
        .await??;
        let catalog = self.catalog(Some(scope.guild)).await?;
        let records = replay_records(&catalog, &stack.recipe)?;
        self
          .compose_stack_admitted(&stack.recipe, &records, scope.owner, cache)
          .await
      })
      .await
  }
}

/// Resolves a stack's persisted IDs without looking up emotes outside the enabled catalog.
///
/// # Errors
///
/// Returns the position of the first unavailable emote.
fn replay_records<'a>(
  catalog: &'a Catalog,
  recipe: &StackRecipe,
) -> Result<Vec<&'a Emote>, StackProblem> {
  resolve(
    catalog,
    recipe
      .layers()
      .iter()
      .map(|layer| StackInput::Id(&layer.id)),
  )
}

/// Resolves exact names and IDs in catalog precedence order without changing layer order.
///
/// # Errors
///
/// Returns the position of the first unavailable emote.
fn resolve<'a, 'input>(
  catalog: &'a Catalog,
  inputs: impl IntoIterator<Item = StackInput<'input>>,
) -> Result<Vec<&'a Emote>, StackProblem> {
  inputs
    .into_iter()
    .enumerate()
    .map(|(index, input)| {
      catalog
        .iter()
        .find(|record| match input {
          StackInput::Name(name) => record.name.eq_ignore_ascii_case(name),
          StackInput::Id(id) => record.id == id,
        })
        .ok_or(StackProblem::Unavailable(index + 1))
    })
    .collect()
}

#[cfg(test)]
mod tests;
