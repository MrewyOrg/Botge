//! `/orbit-emote`: simulates three catalog emotes in chaotic planar gravity via the orbital sidecar.
//!
//! Exists only when `BOTGE_ORBITAL_URL` configures an [`OrbitalClient`]. Defers first, resolves
//! three base catalog emotes plus optional trailing overlays (max 6 tokens total), extracts
//! thumbnails under the render permit, then calls the sidecar after that permit is released.

use std::num::NonZeroU64;

use anyhow::Result;
use botge_app::OrbitalOutcome;
use botge_domain::emotes::{Emote, find_emote};
use botge_orbital::{
  Diagram, MAX_TOKENS, MIN_TOKENS, OrbitalClient, OrbitalError, RenderMode, RolloutConfig,
  RolloutPlan, Scenario, Size,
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
pub(super) const NAME: &str = "orbit-emote";

const RENDER_BUSY: &str = "Botge is rendering too many emotes right now. Try again shortly.";

/// How one orbital rollout ended.
#[derive(Debug)]
enum OrbitalReply {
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
  /// Answers a deferred `/orbit-emote` interaction.
  ///
  /// # Errors
  ///
  /// Returns Discord HTTP errors while editing, deleting, or following up on the reply.
  pub(super) async fn respond_orbital(
    &self,
    http: &Http,
    command: &CommandInteraction,
    client: &OrbitalClient,
  ) -> Result<()> {
    let guild = command
      .guild_id
      .and_then(|guild| NonZeroU64::new(guild.get()));
    let user = NonZeroU64::new(command.user.id.get());
    let outcome = settle(
      tokio::time::timeout(
        DEADLINE,
        self.evaluate_orbital(client, &command.data.options, guild, user),
      )
      .await,
      command.attachment_size_limit as usize,
    );
    match outcome {
      OrbitalReply::Rendered {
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
              "orbital-telemetry.png",
            ));
          if command.channel_id.send_message(http, reply).await.is_err() {
            let followup = CreateInteractionResponseFollowup::new()
              .allowed_mentions(CreateAllowedMentions::new())
              .add_file(CreateAttachment::bytes(png, "orbital-telemetry.png"));
            command.create_followup(http, followup).await?;
          }
        }
      }
      OrbitalReply::Failed(reason) => {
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
  /// [`OrbitalReply::Failed`].
  async fn evaluate_orbital(
    &self,
    client: &OrbitalClient,
    options: &[CommandDataOption],
    guild: Option<NonZeroU64>,
    _user: Option<NonZeroU64>,
  ) -> Result<OrbitalReply> {
    let parsed = match parse_options(options) {
      Ok(parsed) => parsed,
      Err(reason) => return Ok(OrbitalReply::Failed(reason)),
    };
    let metrics = self.application.metrics();
    let catalog = self.application.catalog(guild).await?;
    let Some(emotes) = resolve_emotes(&catalog, &parsed.queries) else {
      return Ok(OrbitalReply::Failed(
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
        return Ok(OrbitalReply::Failed(RENDER_BUSY.into()));
      }
      Err(error) => return Err(error),
    };
    let request = match counted_request(&plan, &thumbnails, metrics) {
      Ok(request) => request,
      Err(reply) => return Ok(reply),
    };
    let verified = match client
      .rollout(&request)
      .await
      .and_then(|response| plan.resolve(response))
    {
      Ok(verified) => verified,
      Err(error) => {
        metrics.orbital(outcome_metric(error));
        return Ok(OrbitalReply::Failed(error.to_string()));
      }
    };
    metrics.orbital(OrbitalOutcome::Built);
    let filename = if parsed.config.mode.animate() {
      "orbit-emote.webp"
    } else {
      "orbit-emote.png"
    };
    Ok(OrbitalReply::Rendered {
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

/// Plans the rollout, recording invalid token lists on the orbital metric counter.
///
/// # Errors
///
/// Returns a failed reply when the emote list does not form three base bodies.
fn counted_plan(
  emotes: Vec<Emote>,
  config: RolloutConfig,
  metrics: &botge_app::Metrics,
) -> Result<RolloutPlan, OrbitalReply> {
  match RolloutPlan::new(emotes, config) {
    Ok(plan) => Ok(plan),
    Err(error) => {
      metrics.orbital(outcome_metric(error));
      Err(OrbitalReply::Failed(
        "Provide exactly 3 base emotes plus optional trailing overlays (max 6 tokens total)."
          .into(),
      ))
    }
  }
}

/// Encodes the sidecar request, recording thumbnail mismatches on the orbital metric counter.
///
/// # Errors
///
/// Returns a failed reply when `thumbnails` does not match the planned emotes.
fn counted_request(
  plan: &RolloutPlan,
  thumbnails: &[Option<Vec<u8>>],
  metrics: &botge_app::Metrics,
) -> Result<botge_orbital::OrbitalRolloutRequest, OrbitalReply> {
  match plan.request(thumbnails) {
    Ok(request) => Ok(request),
    Err(error) => {
      metrics.orbital(outcome_metric(error));
      Err(OrbitalReply::Failed(error.to_string()))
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

/// Parses `/orbit-emote` options into a rollout plan configuration.
///
/// # Errors
///
/// Returns a user-facing validation message when the emote list, scenario, or size is invalid.
fn parse_options(options: &[CommandDataOption]) -> Result<ParsedOptions, String> {
  let Some(input) = string(options, "emotes") else {
    return Err("Enter 3 base emote names (plus optional overlays, up to 6 tokens).".into());
  };
  let queries: Vec<String> = input.split_whitespace().map(str::to_owned).collect();
  if !(MIN_TOKENS..=MAX_TOKENS).contains(&queries.len()) {
    return Err("Choose between 3 and 6 emote tokens forming 3 base bodies.".into());
  }
  let scenario = match string(options, "scenario") {
    Some(value) => Scenario::from_choice(value).ok_or_else(|| {
      "Choose scenario from classic, pythagorean, or unstable-lagrange.".to_owned()
    })?,
    None => Scenario::default(),
  };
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
      scenario,
      size,
      mode,
      diagram,
    },
  })
}

fn settle(
  result: Result<Result<OrbitalReply>, tokio::time::error::Elapsed>,
  limit: usize,
) -> OrbitalReply {
  match result {
    Ok(Ok(OrbitalReply::Rendered {
      bytes,
      diagram_png,
      ..
    })) if bytes.len() > limit || diagram_png.as_ref().is_some_and(|png| png.len() > limit) => {
      OrbitalReply::Failed(
        "The rendered orbit or diagram exceeds Discord's upload limit. Try a smaller size or omit `diagram`."
          .into(),
      )
    }
    Ok(Ok(reply)) => reply,
    Ok(Err(error)) => {
      tracing::warn!(%error, message = "orbital emote request failed");
      let elapsed = error.is::<tokio::time::error::Elapsed>();
      OrbitalReply::Failed(if elapsed { TIMED_OUT } else { FAILED }.into())
    }
    Err(_) => OrbitalReply::Failed(TIMED_OUT.into()),
  }
}

const fn outcome_metric(error: OrbitalError) -> OrbitalOutcome {
  match error {
    OrbitalError::Busy => OrbitalOutcome::Busy,
    OrbitalError::Unavailable => OrbitalOutcome::Unavailable,
    OrbitalError::Refused => OrbitalOutcome::Refused,
    OrbitalError::Invalid => OrbitalOutcome::Invalid,
  }
}

#[cfg(test)]
mod tests;
