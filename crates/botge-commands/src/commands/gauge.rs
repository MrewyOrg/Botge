//! `/gauge-emote`: `SU(3)` lattice gauge pictures from analysis Parts II and III.
//!
//! Registered only when `BOTGE_ANALYSIS_URL` configures an [`AnalysisClient`], like
//! `/path-emote`. `mosaic` samples a 2D Wilson plaquette mosaic on the sidecar, verifies every
//! plaquette with [`MosaicPlan::resolve`], and lays the tile emotes out as a grid. `confine`
//! draws a deterministic flux tube between two emotes from the kernel-checked strong-coupling
//! bounds and needs no sidecar call.

use std::{collections::HashMap, num::NonZeroU64};

use anyhow::Result;
use botge_analysis::{
  AnalysisClient, Cell, Coupling, Dimension, FluxTube, Length, MosaicConfig, MosaicPlan, Pool,
  PoolError, Shape, Size, Source, StrongCoupling,
};
use botge_app::{AnalysisOutcome, GridRequest, Tile};
use botge_domain::emotes::{Emote, find_emote};
use serenity::{
  all::{CommandDataOption, CommandDataOptionValue, CommandInteraction},
  builder::{
    CreateAllowedMentions, CreateAttachment, CreateInteractionResponseFollowup,
    EditInteractionResponse,
  },
  http::Http,
};

use super::{
  Answer, Commands,
  analysis::outcome_metric,
  compose::{DEADLINE, FAILED, TIMED_OUT},
  option, persona, string, subcommand,
};

/// The slash command name.
pub(super) const NAME: &str = "gauge-emote";
/// Part II subcommand: a sampled 2D Wilson plaquette mosaic.
pub(super) const MOSAIC: &str = "mosaic";
/// Part III subcommand: a certified strong-coupling flux tube.
pub(super) const CONFINE: &str = "confine";

/// How one `/gauge-emote` request ended.
#[derive(Debug)]
enum GaugeReply {
  /// Rendered grid bytes and caption.
  Rendered {
    bytes: Vec<u8>,
    filename: &'static str,
    caption: String,
  },
  /// Safe explanation shown ephemerally to the requester.
  Failed(String),
}

impl Commands {
  /// Answers a deferred `/gauge-emote` interaction.
  ///
  /// # Errors
  ///
  /// Returns Discord HTTP errors while editing, deleting, or following up on the reply.
  pub(super) async fn respond_gauge(
    &self,
    http: &Http,
    command: &CommandInteraction,
    client: &AnalysisClient,
  ) -> Result<()> {
    let guild = command
      .guild_id
      .and_then(|guild| NonZeroU64::new(guild.get()));
    let user = NonZeroU64::new(command.user.id.get());
    let outcome = settle(
      tokio::time::timeout(
        DEADLINE,
        self.evaluate_gauge(client, &command.data.options, guild, user),
      )
      .await,
      command.attachment_size_limit as usize,
    );
    match outcome {
      GaugeReply::Rendered {
        bytes,
        filename,
        caption,
      } => {
        let response = EditInteractionResponse::new()
          .allowed_mentions(CreateAllowedMentions::new())
          .content(persona::calm_first_line(&caption))
          .new_attachment(CreateAttachment::bytes(bytes, filename));
        command.edit_response(http, response).await?;
      }
      GaugeReply::Failed(reason) => {
        command.delete_response(http).await?;
        let followup = CreateInteractionResponseFollowup::new()
          .allowed_mentions(CreateAllowedMentions::new())
          .ephemeral(true)
          .content(persona::soft(reason));
        command.create_followup(http, followup).await?;
      }
    }
    Ok(())
  }

  /// Routes the subcommand.
  ///
  /// # Errors
  ///
  /// Returns catalog or rendering errors; invalid options and sidecar failures map to
  /// [`GaugeReply::Failed`].
  async fn evaluate_gauge(
    &self,
    client: &AnalysisClient,
    options: &[CommandDataOption],
    guild: Option<NonZeroU64>,
    user: Option<NonZeroU64>,
  ) -> Result<GaugeReply> {
    match subcommand(options) {
      Some((MOSAIC, arguments)) => self.mosaic(client, arguments, guild, user).await,
      Some((CONFINE, arguments)) => self.confine(arguments, guild, user).await,
      _ => Ok(GaugeReply::Failed(
        "Choose the `mosaic` or `confine` subcommand...".into(),
      )),
    }
  }

  /// Samples, verifies, and renders a plaquette mosaic.
  ///
  /// # Errors
  ///
  /// Returns catalog or rendering errors.
  async fn mosaic(
    &self,
    client: &AnalysisClient,
    options: &[CommandDataOption],
    guild: Option<NonZeroU64>,
    user: Option<NonZeroU64>,
  ) -> Result<GaugeReply> {
    let (config, size) = match parse_mosaic(options) {
      Ok(parsed) => parsed,
      Err(reason) => return Ok(GaugeReply::Failed(reason)),
    };
    let metrics = self.application.metrics();
    let catalog = self.application.catalog(guild).await?;
    let pool = match Pool::spanning(&catalog) {
      Ok(pool) => pool,
      Err(error) => {
        if matches!(error, PoolError::TooFew { .. }) {
          metrics.gauge(AnalysisOutcome::TooFew);
        }
        return Ok(GaugeReply::Failed(format!(
          "I can't sample a plaquette mosaic right now: {error}..."
        )));
      }
    };
    let plan = MosaicPlan::new(pool, config);
    let mosaic = match client
      .wilson(&plan.request())
      .await
      .and_then(|response| plan.resolve(&response))
    {
      Ok(mosaic) => mosaic,
      Err(error) => {
        metrics.gauge(outcome_metric(error));
        return Ok(GaugeReply::Failed(error.to_string()));
      }
    };
    metrics.gauge(AnalysisOutcome::Sampled);
    let (emotes, cells) = distinct(mosaic.emotes());
    let grid = GridRequest {
      emotes: &emotes,
      cells: &cells,
      columns: usize::from(mosaic.shape().width()),
      user,
      scale: size.get(),
      cache: self.cache.as_ref(),
    };
    self.render_grid(grid, mosaic.to_string()).await
  }

  /// Draws a certified flux tube between two catalog emotes.
  ///
  /// # Errors
  ///
  /// Returns catalog or rendering errors.
  async fn confine(
    &self,
    options: &[CommandDataOption],
    guild: Option<NonZeroU64>,
    user: Option<NonZeroU64>,
  ) -> Result<GaugeReply> {
    let parsed = match parse_confine(options) {
      Ok(parsed) => parsed,
      Err(reason) => return Ok(GaugeReply::Failed(reason)),
    };
    let catalog = self.application.catalog(guild).await?;
    // Endpoints match `/path-emote`: overlays draw over other emotes, so they cannot anchor a tube.
    let mut endpoints = [parsed.start, parsed.end].map(|query| {
      let query = query.replace('`', "");
      match find_emote(&catalog, &query) {
        Some(emote) if emote.overlaying => Err(format!(
          "`{query}` is an overlay emote; choose non-overlay emotes for the flux tube."
        )),
        Some(emote) => Ok(emote),
        None => Err(format!(
          "Could not find an unambiguous emote matching `{query}` in this catalog."
        )),
      }
    });
    let [start, end] = &mut endpoints;
    let (start, end) = match (start, end) {
      (Ok(start), Ok(end)) => (*start, *end),
      (Err(reason), _) | (_, Err(reason)) => {
        return Ok(GaugeReply::Failed(core::mem::take(reason)));
      }
    };
    let tube = FluxTube::new(start, end, parsed.coupling, parsed.length);
    let emotes = tube.emotes();
    let cells: Vec<_> = tube
      .cells()
      .into_iter()
      .map(|cell| Some(tile(cell)))
      .collect();
    let grid = GridRequest {
      emotes: &emotes,
      cells: &cells,
      columns: tube.columns(),
      user,
      scale: parsed.size.get(),
      cache: self.cache.as_ref(),
    };
    self.render_grid(grid, tube.to_string()).await
  }

  /// Renders `grid` and pairs it with `caption`.
  ///
  /// # Errors
  ///
  /// Returns preference, provider lookup, download, or rendering failures.
  async fn render_grid(&self, grid: GridRequest<'_>, caption: String) -> Result<GaugeReply> {
    Ok(match self.application.compose_grid(grid).await? {
      Answer::Image(image) => GaugeReply::Rendered {
        bytes: image.bytes,
        filename: image.filename,
        caption,
      },
      Answer::Text(reason) => GaugeReply::Failed(reason),
    })
  }
}

/// Validated `/gauge-emote confine` options.
struct ConfineOptions<'a> {
  start: &'a str,
  end: &'a str,
  coupling: StrongCoupling,
  length: Length,
  size: Size,
}

/// Maps a flux-tube cell onto the grid, with `start` as layer 0 and `end` as layer 1.
const fn tile(cell: Cell) -> Tile {
  Tile {
    layer: match cell.source {
      Source::Start => 0,
      Source::End => 1,
    },
    opacity: cell.opacity,
  }
}

/// Collapses repeated tile emotes into distinct layers and row-major cells that index them.
fn distinct<'a>(tiles: &[&'a Emote]) -> (Vec<&'a Emote>, Vec<Option<Tile>>) {
  let mut layers: Vec<&'a Emote> = Vec::with_capacity(tiles.len());
  let mut seen: HashMap<&str, usize> = HashMap::with_capacity(tiles.len());
  let cells = tiles
    .iter()
    .map(|&emote| {
      let layer = *seen.entry(emote.id.as_str()).or_insert_with(|| {
        layers.push(emote);
        layers.len() - 1
      });
      Some(Tile {
        layer,
        opacity: 1.0,
      })
    })
    .collect();
  (layers, cells)
}

/// Reads an optional integer option.
fn integer(options: &[CommandDataOption], name: &str) -> Option<i64> {
  match option(options, name) {
    Some(&CommandDataOptionValue::Integer(value)) => Some(value),
    _ => None,
  }
}

/// Parses `/gauge-emote mosaic` options.
///
/// # Errors
///
/// Returns a user-facing message for an invalid shape, coupling, or size.
fn parse_mosaic(options: &[CommandDataOption]) -> Result<(MosaicConfig, Size), String> {
  let default = Shape::default();
  let shape = Shape::new(
    integer(options, "width").unwrap_or_else(|| default.width().into()),
    integer(options, "height").unwrap_or_else(|| default.height().into()),
  )
  .map_err(|error| error.to_string())?;
  let coupling = match string(options, "beta") {
    Some(raw) => Coupling::parse_option(raw)
      .ok_or_else(|| "Choose `beta` from 1/2, 1, 2, 3, 4, 6, 9, 12, or 18.".to_owned())?,
    None => Coupling::default(),
  };
  let size = parse_size(options)?;
  Ok((MosaicConfig { shape, coupling }, size))
}

/// Parses `/gauge-emote confine` options.
///
/// # Errors
///
/// Returns a user-facing message for missing endpoints or an invalid dimension, coupling,
/// length, or size.
fn parse_confine(options: &[CommandDataOption]) -> Result<ConfineOptions<'_>, String> {
  let (Some(start), Some(end)) = (string(options, "start"), string(options, "end")) else {
    return Err("Choose two emotes (`start` and `end`) for the flux tube.".into());
  };
  let dimension = integer(options, "dimension")
    .map(Dimension::try_from)
    .transpose()
    .map_err(|error| error.to_string())?
    .unwrap_or_default();
  let coupling = match string(options, "beta") {
    Some(raw) => StrongCoupling::parse_option(dimension, raw).ok_or_else(|| {
      let choices: Vec<_> = StrongCoupling::choices(dimension)
        .map(StrongCoupling::label)
        .collect();
      format!(
        "Choose `beta` for D = {} from {}.",
        dimension.get(),
        choices.join(", ")
      )
    })?,
    None => StrongCoupling::strongest(dimension),
  };
  let length = integer(options, "length")
    .map(Length::try_from)
    .transpose()
    .map_err(|error| error.to_string())?
    .unwrap_or_default();
  Ok(ConfineOptions {
    start,
    end,
    coupling,
    length,
    size: parse_size(options)?,
  })
}

/// Parses the optional provider `size`.
///
/// # Errors
///
/// Returns a user-facing message for a size outside `1..=4`.
fn parse_size(options: &[CommandDataOption]) -> Result<Size, String> {
  integer(options, "size")
    .map(Size::try_from)
    .transpose()
    .map_err(|error| error.to_string())
    .map(Option::unwrap_or_default)
}

fn settle(
  result: Result<Result<GaugeReply>, tokio::time::error::Elapsed>,
  limit: usize,
) -> GaugeReply {
  match result {
    Ok(Ok(GaugeReply::Rendered { bytes, .. })) if bytes.len() > limit => GaugeReply::Failed(
      "The rendered grid exceeds Discord's upload limit. Try a smaller size.".into(),
    ),
    Ok(Ok(reply)) => reply,
    Ok(Err(error)) => {
      tracing::warn!(%error, message = "gauge emote request failed");
      let elapsed = error.is::<tokio::time::error::Elapsed>();
      GaugeReply::Failed(if elapsed { TIMED_OUT } else { FAILED }.into())
    }
    Err(_) => GaugeReply::Failed(TIMED_OUT.into()),
  }
}

#[cfg(test)]
mod tests;
