//! `/path-emote`: samples a harmonic Euclidean worldline bridge between two catalog emotes.
//!
//! Exists only when `BOTGE_ANALYSIS_URL` configures an [`AnalysisClient`]. Defers first, resolves
//! `start` and `end` from the guild catalog, queries the analysis sidecar outside the render
//! permit with zero classical fallback, and renders either an animated looping WebP
//! (`animate = true`, default) or a horizontal worldline strip (`animate = false`), optionally
//! attaching the dark-mode worldline & continuum convergence PNG (`worldline-analysis.png`).

use std::num::NonZeroU64;

use anyhow::Result;
use botge_analysis::{
  AnalysisClient, AnalysisError, Diagram, Frequency, Horizon, LatticeConfig, Plan, Pool,
  RenderMode, Size, Slices,
};
use botge_app::{AnalysisOutcome, SelectedRequest};
use botge_domain::emotes::find_emote;
use serenity::{
  all::{CommandDataOption, CommandDataOptionValue, CommandInteraction},
  builder::{
    CreateAllowedMentions, CreateAttachment, CreateInteractionResponseFollowup, CreateMessage,
    EditInteractionResponse,
  },
  http::Http,
};

use super::{
  Answer, Commands,
  compose::{DEADLINE, FAILED, TIMED_OUT},
  option, string,
};

/// The slash command name.
pub(super) const NAME: &str = "path-emote";

/// How one path-integral evaluation ended.
#[derive(Debug)]
enum WorldlineReply {
  /// Rendered worldline image bytes, optional diagnostic PNG, and caption.
  Rendered {
    bytes: Vec<u8>,
    filename: &'static str,
    diagram_png: Option<Vec<u8>>,
    caption: String,
  },
  /// Safe explanation shown ephemerally to the requester.
  Failed(String),
}

struct ParsedOptions<'a> {
  start_query: &'a str,
  end_query: &'a str,
  config: LatticeConfig,
  mode: RenderMode,
  size: Size,
}

impl Commands {
  /// Answers a deferred `/path-emote` interaction.
  ///
  /// # Errors
  ///
  /// Returns Discord HTTP errors while editing, deleting, or following up on the reply.
  pub(super) async fn respond_analysis(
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
        self.evaluate_path(client, &command.data.options, guild, user),
      )
      .await,
      command.attachment_size_limit as usize,
    );
    match outcome {
      WorldlineReply::Rendered {
        bytes,
        filename,
        diagram_png,
        caption,
      } => {
        let response = EditInteractionResponse::new()
          .allowed_mentions(CreateAllowedMentions::new())
          .content(caption)
          .new_attachment(CreateAttachment::bytes(bytes, filename));
        let message = command.edit_response(http, response).await?;
        if let Some(png) = diagram_png {
          let reply = CreateMessage::new()
            .reference_message(&message)
            .allowed_mentions(CreateAllowedMentions::new().replied_user(false))
            .add_file(CreateAttachment::bytes(
              png.clone(),
              "worldline-analysis.png",
            ));
          if command.channel_id.send_message(http, reply).await.is_err() {
            let followup = CreateInteractionResponseFollowup::new()
              .allowed_mentions(CreateAllowedMentions::new())
              .add_file(CreateAttachment::bytes(png, "worldline-analysis.png"));
            command.create_followup(http, followup).await?;
          }
        }
      }
      WorldlineReply::Failed(reason) => {
        command.delete_response(http).await?;
        let followup = CreateInteractionResponseFollowup::new()
          .allowed_mentions(CreateAllowedMentions::new())
          .ephemeral(true)
          .content(reason);
        command.create_followup(http, followup).await?;
      }
    }
    Ok(())
  }

  /// Resolves endpoints, queries the analysis sidecar, and renders the worldline strip or animation.
  ///
  /// # Errors
  ///
  /// Returns catalog, lookup, or rendering errors; invalid options and sidecar failures map to
  /// [`WorldlineReply::Failed`].
  async fn evaluate_path(
    &self,
    client: &AnalysisClient,
    options: &[CommandDataOption],
    guild: Option<NonZeroU64>,
    user: Option<NonZeroU64>,
  ) -> Result<WorldlineReply> {
    let parsed = match parse_options(options) {
      Ok(parsed) => parsed,
      Err(reason) => return Ok(WorldlineReply::Failed(reason)),
    };

    let metrics = self.application.metrics();
    let catalog = self.application.catalog(guild).await?;
    let Some(emote_start) = find_emote(&catalog, parsed.start_query) else {
      return Ok(WorldlineReply::Failed(format!(
        "Could not find an unambiguous emote matching `{}` in this catalog.",
        parsed.start_query.replace('`', ""),
      )));
    };
    let Some(emote_end) = find_emote(&catalog, parsed.end_query) else {
      return Ok(WorldlineReply::Failed(format!(
        "Could not find an unambiguous emote matching `{}` in this catalog.",
        parsed.end_query.replace('`', ""),
      )));
    };

    let pool = match Pool::new(&catalog) {
      Ok(pool) => pool,
      Err(error) => {
        metrics.analysis(AnalysisOutcome::TooFew);
        return Ok(WorldlineReply::Failed(format!(
          "Cannot compute an emote path integral: {error}."
        )));
      }
    };
    let plan = match Plan::new(pool, emote_start, emote_end, parsed.config) {
      Ok(plan) => plan,
      Err(error) => {
        return Ok(WorldlineReply::Failed(format!(
          "Cannot compute an emote path integral: {error}."
        )));
      }
    };

    let worldline = match client
      .evaluate(&plan.request())
      .await
      .and_then(|response| plan.resolve(response))
    {
      Ok(worldline) => worldline,
      Err(error) => {
        metrics.analysis(outcome_metric(error));
        return Ok(WorldlineReply::Failed(error.to_string()));
      }
    };

    metrics.analysis(AnalysisOutcome::Sampled);
    let caption = worldline.to_string();
    let diagram_png = worldline.diagram_png().map(<[u8]>::to_vec);
    let selected = SelectedRequest {
      emotes: worldline.emotes(),
      user,
      scale: parsed.size.get(),
      cache: self.cache.as_ref(),
    };
    let composition = match parsed.mode {
      RenderMode::Strip => self.application.compose_selected(selected).await?,
      RenderMode::Animate => self.application.compose_sequence(selected).await?,
    };
    Ok(match composition {
      Answer::Image(image) => WorldlineReply::Rendered {
        bytes: image.bytes,
        filename: image.filename,
        diagram_png,
        caption,
      },
      Answer::Text(reason) => WorldlineReply::Failed(reason),
    })
  }
}

/// Parses `/path-emote` slash command options into validated bounds.
///
/// # Errors
///
/// Returns a user-facing validation message when an endpoint or lattice parameter is invalid.
fn parse_options(options: &[CommandDataOption]) -> std::result::Result<ParsedOptions<'_>, String> {
  let Some(start_query) = string(options, "start") else {
    return Err("Choose two emotes (`start` and `end`) for the path integral.".into());
  };
  let Some(end_query) = string(options, "end") else {
    return Err("Choose two emotes (`start` and `end`) for the path integral.".into());
  };
  let slices = match option(options, "slices") {
    Some(&CommandDataOptionValue::Integer(value)) => {
      Slices::try_from(value).map_err(|error| error.to_string())?
    }
    _ => Slices::default(),
  };
  let horizon = match option(options, "horizon") {
    Some(&CommandDataOptionValue::Integer(value)) => {
      Horizon::try_from(value).map_err(|error| error.to_string())?
    }
    _ => Horizon::default(),
  };
  let omega = match string(options, "omega") {
    Some(raw) => {
      Frequency::parse_option(raw).ok_or_else(|| "Choose `omega` from 0.5, 1, or 2.".to_owned())?
    }
    None => Frequency::default(),
  };
  let mode = match option(options, "animate") {
    Some(&CommandDataOptionValue::Boolean(false)) => RenderMode::Strip,
    _ => RenderMode::Animate,
  };
  let diagram = match option(options, "diagram") {
    Some(&CommandDataOptionValue::Boolean(true)) => Diagram::Include,
    _ => Diagram::Omit,
  };
  let size = match option(options, "size") {
    Some(&CommandDataOptionValue::Integer(value)) => {
      Size::try_from(value).map_err(|error| error.to_string())?
    }
    _ => Size::default(),
  };
  Ok(ParsedOptions {
    start_query,
    end_query,
    config: LatticeConfig {
      slices,
      horizon,
      omega,
      diagram,
    },
    mode,
    size,
  })
}

fn settle(
  result: Result<Result<WorldlineReply>, tokio::time::error::Elapsed>,
  limit: usize,
) -> WorldlineReply {
  match result {
    Ok(Ok(WorldlineReply::Rendered {
      bytes,
      diagram_png,
      ..
    })) if bytes.len() > limit || diagram_png.as_ref().is_some_and(|png| png.len() > limit) => {
      WorldlineReply::Failed(
        "The rendered worldline or diagram exceeds Discord's upload limit. Try a smaller size, fewer slices, or omit `diagram`."
          .into(),
      )
    }
    Ok(Ok(reply)) => reply,
    Ok(Err(error)) => {
      tracing::warn!(%error, message = "analysis emote request failed");
      let elapsed = error.is::<tokio::time::error::Elapsed>();
      WorldlineReply::Failed(if elapsed { TIMED_OUT } else { FAILED }.into())
    }
    Err(_) => WorldlineReply::Failed(TIMED_OUT.into()),
  }
}

const fn outcome_metric(error: AnalysisError) -> AnalysisOutcome {
  match error {
    AnalysisError::Busy => AnalysisOutcome::Busy,
    AnalysisError::Unavailable => AnalysisOutcome::Unavailable,
    AnalysisError::Refused => AnalysisOutcome::Refused,
    AnalysisError::Invalid => AnalysisOutcome::Invalid,
  }
}

#[cfg(test)]
mod tests;
