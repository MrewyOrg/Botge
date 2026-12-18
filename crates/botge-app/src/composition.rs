//! Application composition workflow: resolution, saved preferences and render admission.
use super::{Application, Catalog, metrics::Outcome};
use anyhow::Result;
use botge_domain::emotes::{Emote, find_emote, valid_seven_id};
use botge_domain::stacks::{Placement, StackFit, StackProblem, StackRecipe};
use botge_emotes::rendering::{self, Layer, RenderOptions, Tile};
use std::{
  num::NonZeroU64,
  time::{Duration, Instant},
};
use url::Url;

/// Provider variant scale used when a request does not choose one.
pub const DEFAULT_SCALE: u16 = 2;

/// Maximum time an adapter waits for a Discord composition before reporting a timeout.
pub const COMPOSITION_DEADLINE: Duration = Duration::from_secs(40);

/// Longest input name, in characters, that an unavailable-emote reply repeats.
const MAX_REPLY_NAME_CHARS: usize = 100;

/// How overlays fit the column of the base emote they draw over.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Fit {
  /// Overlays keep their aspect ratio.
  #[default]
  Natural,
  /// Overlays stretch to fill the column height.
  Stretch,
}

/// Validated command intent, independent of Discord interaction types.
#[derive(Clone, Copy, Debug)]
pub struct ComposeRequest<'a> {
  /// Input names or explicit provider/media references, in display order.
  pub input: &'a str,
  /// Guild whose enabled catalog should be resolved.
  pub guild: Option<NonZeroU64>,
  /// Authenticated command author whose saved border applies.
  pub user: Option<NonZeroU64>,
  /// Provider variant scale, defaulting to [`DEFAULT_SCALE`].
  pub scale: Option<u16>,
  /// How overlays fit their column.
  pub fit: Fit,
  /// Optional operator-configured media cache URL.
  pub cache: Option<&'a Url>,
}
/// Already chosen catalog records to render in display order, without resolving names again.
#[derive(Clone, Copy, Debug)]
pub struct SelectedRequest<'a> {
  /// Catalog records in display order; each overlay draws over the preceding base emote.
  pub emotes: &'a [&'a Emote],
  /// Authenticated command author whose saved border applies.
  pub user: Option<NonZeroU64>,
  /// Provider variant scale.
  pub scale: u16,
  /// Optional operator-configured media cache URL.
  pub cache: Option<&'a Url>,
}

/// Already chosen catalog records laid out as a static grid of first frames.
#[derive(Clone, Copy, Debug)]
pub struct GridRequest<'a> {
  /// Distinct catalog records that the cells draw from.
  pub emotes: &'a [&'a Emote],
  /// Row-major cells indexing [`Self::emotes`]; `None` leaves a cell empty.
  pub cells: &'a [Option<Tile>],
  /// Cells per row.
  pub columns: usize,
  /// Authenticated command author whose saved border applies.
  pub user: Option<NonZeroU64>,
  /// Provider variant scale.
  pub scale: u16,
  /// Optional operator-configured media cache URL.
  pub cache: Option<&'a Url>,
}

/// Most layers one composition renders.
const MAX_LAYERS: usize = 32;

/// A composition outcome with an image payload or a user-facing explanation.
#[derive(Debug)]
pub enum Composition<I = rendering::Image> {
  /// A safe explanation of an unavailable or rejected composition.
  Text(String),
  /// The rendered image and any data associated with it by the caller.
  Image(I),
}
impl Application {
  /// Looks up a border only when the reply has an associated user.
  ///
  /// # Errors
  ///
  /// Returns saved-preference database or blocking-task errors. An absent user or saved border
  /// produces `Ok(None)`.
  async fn border(&self, user: Option<NonZeroU64>) -> Result<Option<u32>> {
    let Some(user) = user else {
      return Ok(None);
    };
    self.border_for_user(user).await
  }

  /// Resolves one token without changing the catalog or persisted guild additions.
  ///
  /// Explicit IDs fetch current 7TV metadata. Named additions saved without variants are
  /// refreshed for this render, retaining their saved overlay flag. Discord media is a fallback
  /// only when no catalog entry matches.
  ///
  /// # Errors
  ///
  /// Returns an error if resolving an individual 7TV emote fails. An unavailable or invalid
  /// media reference produces `Ok(None)`; no guild addition is persisted.
  async fn resolve_layer(
    &self,
    catalog: &Catalog,
    token: &str,
    scale: u16,
  ) -> Result<Option<Layer>> {
    if let Some(id) = token.strip_prefix("7tv:") {
      return Ok(
        self
          .fetch_added(id)
          .await?
          .as_ref()
          .and_then(|emote| Layer::emote_at(emote, scale)),
      );
    }
    let Some(emote) = find_emote(catalog, token) else {
      return Ok(Layer::discord(token));
    };
    self.layer_for(emote, scale).await
  }

  /// Builds the layer for one catalog record at `scale`.
  ///
  /// Named additions saved without variants are refreshed for this render, retaining their saved
  /// overlay flag.
  ///
  /// # Errors
  ///
  /// Returns an error if refreshing an individual 7TV addition fails. A record without a usable
  /// image produces `Ok(None)`.
  async fn layer_for(&self, emote: &Emote, scale: u16) -> Result<Option<Layer>> {
    if emote.sizes.is_empty() && emote.added && valid_seven_id(&emote.id) {
      return Ok(
        self
          .fetch_added(&emote.id)
          .await?
          .as_ref()
          .and_then(|fresh| {
            let mut layer = Layer::emote_at(fresh, scale)?;
            layer.overlay = emote.overlaying;
            Some(layer)
          }),
      );
    }
    Ok(Layer::emote_at(emote, scale))
  }

  /// Extracts one static PNG or animated WebP sprite per emote while holding a render permit.
  ///
  /// The `scale` (`1..=4`) maps to target sprite pixels (`48`, `64`, `96`, `128`). The permit is
  /// dropped before this function returns, so a later sidecar call does not keep a render slot.
  ///
  /// # Errors
  ///
  /// Returns an error when every render slot is busy, a saved emote cannot be refreshed, or
  /// sprite extraction fails. An emote without an allowlisted image yields `None`.
  pub async fn emote_thumbnails(
    &self,
    emotes: &[Emote],
    scale: u16,
    cache: Option<&Url>,
  ) -> Result<Vec<Option<Vec<u8>>>> {
    let Ok(permit) = self.render_slot.try_acquire() else {
      anyhow::bail!("Botge is rendering too many emotes right now. Try again shortly.");
    };
    let sprite_px = [48u16, 64, 96, 128]
      .get(usize::from(scale.saturating_sub(1)))
      .copied()
      .unwrap_or(128);
    let mut thumbnails = Vec::with_capacity(emotes.len());
    for emote in emotes {
      let Some(layer) = self.layer_for(emote, scale).await? else {
        thumbnails.push(None);
        continue;
      };
      let sprite = rendering::emote_sprite(self.client.http(), &layer, cache, sprite_px).await?;
      thumbnails.push(Some(sprite));
    }
    drop(permit);
    Ok(thumbnails)
  }

  /// Resolves the input in order and holds a render permit through the download and composition.
  ///
  /// A `7tv:` token resolves by ID when individual 7TV additions are enabled. Other tokens
  /// resolve against the catalog or Discord media syntax. If any token is unavailable,
  /// the reply identifies that token and skips the render. A single input without a border
  /// is sent as the selected provider variant's original attachment. Scale defaults to 2;
  /// the renderer receives native-size layers rather than the command's provider scale.
  ///
  /// # Errors
  ///
  /// Returns catalog, preference, provider lookup, download, or rendering failures.
  /// Missing input, unavailable names, and admission rejection are returned as text answers.
  /// Every outcome is counted in [`Self::metrics`]; images also record their duration.
  pub async fn compose(&self, request: ComposeRequest<'_>) -> Result<Composition> {
    let started = Instant::now();
    let tokens: Vec<_> = request
      .input
      .split_whitespace()
      .take(MAX_LAYERS + 1)
      .collect();
    if tokens.is_empty() || tokens.len() > MAX_LAYERS {
      return Ok(self.reject_count(started));
    }
    self
      .admit(started, self.compose_admitted(request, tokens))
      .await
  }

  /// Renders already chosen catalog records under the same admission and metrics as
  /// [`Self::compose`].
  ///
  /// Records are not looked up by name again, so case-insensitive duplicates and names with
  /// spaces render exactly the chosen entries. Sizeless additions are refreshed as in
  /// [`Self::compose`]; a single record without a border keeps its original attachment, and
  /// overlays keep their aspect ratio ([`Fit::Natural`]).
  ///
  /// # Errors
  ///
  /// Returns preference, provider lookup, download, or rendering failures. An empty or oversized
  /// selection, a record without an image and admission rejection are returned as text answers.
  pub async fn compose_selected(&self, request: SelectedRequest<'_>) -> Result<Composition> {
    let started = Instant::now();
    if request.emotes.is_empty() || request.emotes.len() > MAX_LAYERS {
      return Ok(self.reject_count(started));
    }
    self
      .admit(started, self.compose_selected_admitted(request))
      .await
  }

  /// Renders already chosen worldline emotes as an animated sequence with progress bar.
  ///
  /// # Errors
  ///
  /// Returns preference, provider lookup, download, or rendering failures. Invalid frame counts
  /// or unavailable emotes return text answers.
  pub async fn compose_sequence(&self, request: SelectedRequest<'_>) -> Result<Composition> {
    let started = Instant::now();
    if !(2..=MAX_LAYERS).contains(&request.emotes.len()) {
      return Ok(self.reject_count(started));
    }
    self
      .admit(started, self.compose_sequence_admitted(request))
      .await
  }

  /// Renders already chosen catalog records as a static grid under the same admission and
  /// metrics as [`Self::compose`].
  ///
  /// # Errors
  ///
  /// Returns preference, provider lookup, download, or rendering failures. An empty or oversized
  /// selection, a record without an image and admission rejection are returned as text answers.
  pub async fn compose_grid(&self, request: GridRequest<'_>) -> Result<Composition> {
    let started = Instant::now();
    if request.emotes.is_empty()
      || request.emotes.len() > MAX_LAYERS
      || request.cells.len() > MAX_LAYERS
    {
      return Ok(self.reject_count(started));
    }
    self
      .admit(started, self.compose_grid_admitted(request))
      .await
  }

  /// Renders admitted catalog records with the placements stored in a validated stack recipe.
  ///
  /// The caller supplies the current catalog records in recipe order. The saved placement wins
  /// over the records' current overlay flags, including when a legacy image has to be refreshed.
  ///
  /// # Errors
  ///
  /// Returns preference, provider, download, or rendering errors. An unavailable layer
  /// produces a text response.
  pub(crate) async fn compose_stack_admitted(
    &self,
    recipe: &StackRecipe,
    records: &[&Emote],
    owner: NonZeroU64,
    cache: Option<&Url>,
  ) -> Result<Composition> {
    let fit = match recipe.fit() {
      StackFit::Natural => Fit::Natural,
      StackFit::Stretch => Fit::Stretch,
    };
    anyhow::ensure!(
      records.len() == recipe.layers().len(),
      "Stack catalog selection size differs from its recipe"
    );
    let mut layers = Vec::with_capacity(records.len());
    for (index, (emote, saved)) in records.iter().zip(recipe.layers()).enumerate() {
      let Some(mut layer) = self.layer_for(emote, recipe.scale()).await? else {
        return Ok(Composition::Text(
          StackProblem::Unavailable(index + 1).to_string(),
        ));
      };
      layer.overlay = saved.placement == Placement::Overlay;
      layers.push(layer);
    }
    self.render_layers(&layers, Some(owner), fit, cache).await
  }

  /// Counts and explains a request with no layers or more than [`MAX_LAYERS`].
  fn reject_count(&self, started: Instant) -> Composition {
    self
      .metrics
      .composition(Outcome::Rejected, started.elapsed());
    Composition::Text(format!("Enter between 1 and {MAX_LAYERS} emotes."))
  }

  /// Runs `work` while holding a render permit and counts its outcome.
  ///
  /// # Errors
  ///
  /// Propagates the failure of `work`; an unavailable permit is a text answer.
  pub(crate) async fn admit<I>(
    &self,
    started: Instant,
    work: impl Future<Output = Result<Composition<I>>>,
  ) -> Result<Composition<I>> {
    let Ok(_permit) = self.render_slot.try_acquire() else {
      self.metrics.composition(Outcome::Busy, started.elapsed());
      return Ok(Composition::Text(
        "Botge is rendering too many emotes right now. Try again shortly.".into(),
      ));
    };
    let result = work.await;
    let outcome = match &result {
      Ok(Composition::Image(_)) => Outcome::Image,
      Ok(Composition::Text(_)) => Outcome::Rejected,
      Err(_) => Outcome::Error,
    };
    self.metrics.composition(outcome, started.elapsed());
    result
  }

  /// Builds layers for admitted records while the caller holds the render permit.
  ///
  /// # Errors
  ///
  /// Returns preference, provider lookup, download, or rendering failures.
  async fn compose_selected_admitted(&self, request: SelectedRequest<'_>) -> Result<Composition> {
    let mut layers = Vec::with_capacity(request.emotes.len());
    for emote in request.emotes {
      let Some(layer) = self.layer_for(emote, request.scale).await? else {
        return Ok(unavailable(&emote.name));
      };
      layers.push(layer);
    }
    self
      .render_layers(&layers, request.user, Fit::Natural, request.cache)
      .await
  }

  /// Builds layers for admitted sequence frames while the caller holds the render permit.
  ///
  /// # Errors
  ///
  /// Returns preference, provider lookup, download, or animation rendering failures.
  async fn compose_sequence_admitted(&self, request: SelectedRequest<'_>) -> Result<Composition> {
    let mut layers = Vec::with_capacity(request.emotes.len());
    for emote in request.emotes {
      let Some(layer) = self.layer_for(emote, request.scale).await? else {
        return Ok(unavailable(&emote.name));
      };
      layers.push(layer);
    }
    let border = self.border(request.user).await?;
    let image = rendering::compose_sequence(
      self.client.http(),
      &layers,
      request.cache,
      RenderOptions {
        size_pixels: None,
        stretch: false,
        border,
      },
    )
    .await?;
    Ok(Composition::Image(image))
  }

  /// Builds layers for an admitted grid while the caller holds the render permit.
  ///
  /// # Errors
  ///
  /// Returns preference, provider lookup, download, or grid rendering failures.
  async fn compose_grid_admitted(&self, request: GridRequest<'_>) -> Result<Composition> {
    let mut layers = Vec::with_capacity(request.emotes.len());
    for emote in request.emotes {
      let Some(layer) = self.layer_for(emote, request.scale).await? else {
        return Ok(unavailable(&emote.name));
      };
      layers.push(layer);
    }
    let border = self.border(request.user).await?;
    let image = rendering::compose_grid(
      self.client.http(),
      &layers,
      request.cells,
      request.columns,
      request.cache,
      RenderOptions {
        size_pixels: None,
        stretch: false,
        border,
      },
    )
    .await?;
    Ok(Composition::Image(image))
  }

  /// Resolves and renders admitted input while the caller holds the render permit.
  ///
  /// # Errors
  ///
  /// Returns catalog, preference, provider lookup, download, or rendering failures.
  async fn compose_admitted<'a>(
    &self,
    request: ComposeRequest<'a>,
    mut tokens: Vec<&'a str>,
  ) -> Result<Composition> {
    let ComposeRequest {
      input,
      guild,
      user,
      scale,
      fit,
      cache,
    } = request;
    let catalog = self.catalog(guild).await?;
    // An exact catalog match can itself contain spaces.
    if tokens.len() > 1
      && catalog
        .iter()
        .any(|emote| emote.name.eq_ignore_ascii_case(input.trim()))
    {
      tokens = vec![input.trim()];
    }

    let scale = scale.unwrap_or(DEFAULT_SCALE);
    let mut layers = Vec::with_capacity(tokens.len());
    for batch in tokens.chunks(4) {
      let catalog = &catalog;
      let found = futures_util::future::join_all(batch.iter().map(|&name| async move {
        let layer = self.resolve_layer(catalog, name, scale).await?;
        Ok::<_, anyhow::Error>((name, layer))
      }))
      .await;
      for result in found {
        let (name, layer) = result?;
        let Some(layer) = layer else {
          return Ok(unavailable(name));
        };
        layers.push(layer);
      }
    }
    self.render_layers(&layers, user, fit, cache).await
  }

  /// Applies the user's border and renders the layers, keeping a lone unbordered original.
  ///
  /// # Errors
  ///
  /// Returns preference, download, or rendering failures.
  async fn render_layers(
    &self,
    layers: &[Layer],
    user: Option<NonZeroU64>,
    fit: Fit,
    cache: Option<&Url>,
  ) -> Result<Composition> {
    let border = self.border(user).await?;
    // A single unmodified image can retain its original bytes and timing.
    if let [layer] = layers
      && border.is_none()
    {
      return Ok(Composition::Image(
        rendering::original(self.client.http(), layer, cache).await?,
      ));
    }
    let image = rendering::compose(
      self.client.http(),
      layers,
      cache,
      RenderOptions {
        size_pixels: None,
        stretch: fit == Fit::Stretch,
        border,
      },
    )
    .await?;
    Ok(Composition::Image(image))
  }
}

/// Names an input that has no available emote, without breaking its inline code span.
fn unavailable(name: &str) -> Composition {
  Composition::Text(format!(
    "No available emote matches `{}`.",
    name
      .replace('`', "")
      .chars()
      .take(MAX_REPLY_NAME_CHARS)
      .collect::<String>()
  ))
}

#[cfg(test)]
mod tests;
