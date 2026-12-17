//! `/robot-emote`: builds a certified 3D emote composition through the robotics sidecar.
//!
//! Exists only when `BOTGE_ROBOTICS_URL` configures a [`RoboticsClient`]. Defers first, resolves
//! one to four catalog emotes, extracts thumbnails under the render permit, then calls the
//! sidecar only after that permit is released.

use std::num::NonZeroU64;

use anyhow::Result;
use botge_app::RoboticsOutcome;
use botge_domain::emotes::{Emote, find_emote};
use botge_robotics::{
  Diagram, RenderMode, RoboticsClient, RoboticsError, RolloutConfig, RolloutPlan, Size,
};
use serenity::{
  all::{CommandDataOption, CommandDataOptionValue, CommandInteraction},
  builder::{
    CreateAllowedMentions, CreateAttachment, CreateInteractionResponseFollowup, CreateMessage,
    EditInteractionResponse,
  },
  http::Http,
};

use super::{
  Commands,
  compose::{DEADLINE, FAILED, TIMED_OUT},
  option, string,
};

/// The slash command name.
pub(super) const NAME: &str = "robot-emote";

const RENDER_BUSY: &str = "Botge is rendering too many emotes right now. Try again shortly.";

/// How one robotics rollout ended.
#[derive(Debug)]
enum RoboticsReply {
  /// Verified media, optional telemetry PNG, and caption.
  Rendered {
    bytes: Vec<u8>,
    filename: &'static str,
    diagram_png: Option<Vec<u8>>,
    caption: String,
  },
  /// Safe explanation shown ephemerally to the requester.
  Failed(String),
}

impl Commands {
  /// Answers a deferred `/robot-emote` interaction.
  ///
  /// # Errors
  ///
  /// Returns Discord HTTP errors while editing, deleting, or following up on the reply.
  pub(super) async fn respond_robotics(
    &self,
    http: &Http,
    command: &CommandInteraction,
    client: &RoboticsClient,
  ) -> Result<()> {
    let guild = command
      .guild_id
      .and_then(|guild| NonZeroU64::new(guild.get()));
    let user = NonZeroU64::new(command.user.id.get());
    let outcome = settle(
      tokio::time::timeout(
        DEADLINE,
        self.evaluate_robotics(client, &command.data.options, guild, user),
      )
      .await,
      command.attachment_size_limit as usize,
    );
    match outcome {
      RoboticsReply::Rendered {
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
              "robotics-telemetry.png",
            ));
          if command.channel_id.send_message(http, reply).await.is_err() {
            let followup = CreateInteractionResponseFollowup::new()
              .allowed_mentions(CreateAllowedMentions::new())
              .add_file(CreateAttachment::bytes(png, "robotics-telemetry.png"));
            command.create_followup(http, followup).await?;
          }
        }
      }
      RoboticsReply::Failed(reason) => {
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

  /// Resolves emotes, thumbnails, and one verified sidecar rollout.
  ///
  /// # Errors
  ///
  /// Returns catalog or thumbnail errors. Invalid options and sidecar failures become
  /// [`RoboticsReply::Failed`].
  async fn evaluate_robotics(
    &self,
    client: &RoboticsClient,
    options: &[CommandDataOption],
    guild: Option<NonZeroU64>,
    _user: Option<NonZeroU64>,
  ) -> Result<RoboticsReply> {
    let parsed = match parse_options(options) {
      Ok(parsed) => parsed,
      Err(reason) => return Ok(RoboticsReply::Failed(reason)),
    };
    let metrics = self.application.metrics();
    let catalog = self.application.catalog(guild).await?;
    let Some(emotes) = resolve_emotes(&catalog, &parsed.queries) else {
      return Ok(RoboticsReply::Failed(
        "Could not find an unambiguous emote matching that name in this catalog.".into(),
      ));
    };
    let plan = match counted_plan(emotes.clone(), parsed.config, metrics) {
      Ok(plan) => plan,
      Err(reply) => return Ok(reply),
    };
    let thumbnails = match self
      .application
      .emote_thumbnails(&emotes, parsed.config.size.get(), self.cache.as_ref())
      .await
    {
      Ok(thumbnails) => thumbnails,
      Err(error) if error.to_string() == RENDER_BUSY => {
        return Ok(RoboticsReply::Failed(RENDER_BUSY.into()));
      }
      Err(error) => return Err(error),
    };
    let request = match counted_request(&plan, &thumbnails, metrics) {
      Ok(request) => request,
      Err(reply) => return Ok(reply),
    };
    let verified = match client
      .compose_rollout(&request)
      .await
      .and_then(|response| plan.resolve(response))
    {
      Ok(verified) => verified,
      Err(error) => {
        metrics.robotics(outcome_metric(error));
        return Ok(RoboticsReply::Failed(error.to_string()));
      }
    };
    metrics.robotics(RoboticsOutcome::Built);
    let filename = if parsed.config.mode.animate() {
      "robot-compose.webp"
    } else {
      "robot-compose.png"
    };
    Ok(RoboticsReply::Rendered {
      bytes: verified.media().to_vec(),
      filename,
      diagram_png: verified.diagram_png().map(<[u8]>::to_vec),
      caption: verified.to_string(),
    })
  }
}

struct ParsedOptions {
  queries: Vec<String>,
  config: RolloutConfig,
}

/// Plans the rollout, recording an invalid list on the robotics counter.
///
/// # Errors
///
/// Returns a failed reply when the emote names cannot be laid out.
fn counted_plan(
  emotes: Vec<Emote>,
  config: RolloutConfig,
  metrics: &botge_app::Metrics,
) -> Result<RolloutPlan, RoboticsReply> {
  match RolloutPlan::new(emotes, config) {
    Ok(plan) => Ok(plan),
    Err(error) => {
      metrics.robotics(outcome_metric(error));
      Err(RoboticsReply::Failed(error.to_string()))
    }
  }
}

/// Encodes the sidecar request, recording a thumbnail mismatch on the counter.
///
/// # Errors
///
/// Returns a failed reply when `thumbnails` does not match the planned emotes.
fn counted_request(
  plan: &RolloutPlan,
  thumbnails: &[Option<Vec<u8>>],
  metrics: &botge_app::Metrics,
) -> Result<botge_robotics::ComposeRolloutRequest, RoboticsReply> {
  match plan.request(thumbnails) {
    Ok(request) => Ok(request),
    Err(error) => {
      metrics.robotics(outcome_metric(error));
      Err(RoboticsReply::Failed(error.to_string()))
    }
  }
}

fn resolve_emotes<'a>(
  catalog: impl Copy + IntoIterator<Item = &'a Emote, IntoIter: Clone + ExactSizeIterator>,
  queries: &[String],
) -> Option<Vec<Emote>> {
  let mut emotes = Vec::with_capacity(queries.len());
  for query in queries {
    emotes.push(find_emote(catalog, query)?.clone());
  }
  Some(emotes)
}

/// Parses `/robot-emote` options into a rollout plan configuration.
///
/// # Errors
///
/// Returns a user-facing validation message when the emote list or size is invalid.
fn parse_options(options: &[CommandDataOption]) -> Result<ParsedOptions, String> {
  let Some(input) = string(options, "emotes") else {
    return Err("Enter between 1 and 4 emote names.".into());
  };
  let queries: Vec<String> = input.split_whitespace().map(str::to_owned).collect();
  if !(1..=4).contains(&queries.len()) {
    return Err("Choose between 1 and 4 emotes.".into());
  }
  let size = match option(options, "size") {
    Some(&CommandDataOptionValue::Integer(value)) => {
      Size::try_from(value).map_err(|error| error.to_string())?
    }
    _ => Size::default(),
  };
  let mode = match option(options, "animate") {
    Some(&CommandDataOptionValue::Boolean(false)) => RenderMode::Strip,
    _ => RenderMode::Animate,
  };
  let diagram = match option(options, "diagram") {
    Some(&CommandDataOptionValue::Boolean(true)) => Diagram::Include,
    _ => Diagram::Omit,
  };
  Ok(ParsedOptions {
    queries,
    config: RolloutConfig {
      size,
      mode,
      diagram,
    },
  })
}

fn settle(
  result: Result<Result<RoboticsReply>, tokio::time::error::Elapsed>,
  limit: usize,
) -> RoboticsReply {
  match result {
    Ok(Ok(RoboticsReply::Rendered {
      bytes,
      diagram_png,
      ..
    })) if bytes.len() > limit || diagram_png.as_ref().is_some_and(|png| png.len() > limit) => {
      RoboticsReply::Failed(
        "The rendered composition or diagram exceeds Discord's upload limit. Try a smaller size or omit `diagram`."
          .into(),
      )
    }
    Ok(Ok(reply)) => reply,
    Ok(Err(error)) => {
      tracing::warn!(%error, message = "robotics emote request failed");
      let elapsed = error.is::<tokio::time::error::Elapsed>();
      RoboticsReply::Failed(if elapsed { TIMED_OUT } else { FAILED }.into())
    }
    Err(_) => RoboticsReply::Failed(TIMED_OUT.into()),
  }
}

const fn outcome_metric(error: RoboticsError) -> RoboticsOutcome {
  match error {
    RoboticsError::Busy => RoboticsOutcome::Busy,
    RoboticsError::Unavailable => RoboticsOutcome::Unavailable,
    RoboticsError::Refused => RoboticsOutcome::Refused,
    RoboticsError::Invalid => RoboticsOutcome::Invalid,
  }
}

#[cfg(test)]
mod tests;
