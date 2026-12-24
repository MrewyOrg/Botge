//! `/quantum-emote`: runs either `pair` (Part I spectral Bell draw) or `talbot` (Part II 2D
//! Talbot revival propagator on the Q# sidecar).
//!
//! The command exists only when `BOTGE_QUANTUM_URL` configures a [`QuantumClient`]. It defers
//! first, fetches any needed emote thumbnail under the render permit and releases it before calling
//! the sidecar. Nothing is retried and no classical randomness or FFT replaces a failed call:
//! failures explain themselves ephemerally and delete the deferred reply.

use std::num::NonZeroU64;

use anyhow::Result;
use botge_app::{QuantumOutcome, SelectedRequest};
use botge_domain::emotes::find_emote;
use botge_quantum::{
  Diagram, OutOfRange, Plan, Pools, QuantumClient, QuantumError, Size, Steps, TALBOT_DEFAULT_BITS,
  TalbotConfig, TalbotMode, TalbotPlan, TalbotTau,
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
  Answer, Commands,
  compose::{DEADLINE, FAILED, TIMED_OUT},
  option, string, subcommand,
};

/// The slash command name.
pub(super) const NAME: &str = "quantum-emote";
/// Subcommand for Part I spectral Bell emote pairing.
pub(super) const PAIR: &str = "pair";
/// Subcommand for Part II 2D Talbot revival propagation.
pub(super) const TALBOT: &str = "talbot";

const RENDER_BUSY: &str = "Botge is rendering too many emotes right now. Try again shortly.";

/// How one quantum request ended.
#[derive(Debug)]
enum Draw {
  /// The rendered media, optional marginal carpet PNG, and caption.
  Drawn {
    /// Encoded image bytes.
    bytes: Vec<u8>,
    /// Upload filename chosen by the renderer.
    filename: &'static str,
    /// Optional dark-mode 1D Talbot marginal carpet PNG.
    diagram_png: Option<Vec<u8>>,
    /// Caption naming the circuit and drawn emote(s).
    caption: String,
  },
  /// Why nothing was drawn, shown only to the requester.
  Failed(String),
}

impl Commands {
  /// Answers a deferred `/quantum-emote` interaction.
  ///
  /// # Errors
  ///
  /// Returns Discord HTTP errors while editing, deleting or following up on the reply. Draw
  /// failures are explained to the requester instead.
  pub(super) async fn respond_quantum(
    &self,
    http: &Http,
    command: &CommandInteraction,
    client: &QuantumClient,
  ) -> Result<()> {
    let guild = command
      .guild_id
      .and_then(|guild| NonZeroU64::new(guild.get()));
    let user = NonZeroU64::new(command.user.id.get());
    let draw = settle(
      tokio::time::timeout(
        DEADLINE,
        self.draw(client, &command.data.options, guild, user),
      )
      .await,
      command.attachment_size_limit as usize,
    );
    match draw {
      Draw::Drawn {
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
            .add_file(CreateAttachment::bytes(png.clone(), "talbot-carpet.png"));
          if command.channel_id.send_message(http, reply).await.is_err() {
            let followup = CreateInteractionResponseFollowup::new()
              .allowed_mentions(CreateAllowedMentions::new())
              .add_file(CreateAttachment::bytes(png, "talbot-carpet.png"));
            command.create_followup(http, followup).await?;
          }
        }
      }
      // The explanation is sent before the public placeholder is removed, so a failed deletion
      // still leaves the requester an answer.
      Draw::Failed(reason) => {
        let followup = CreateInteractionResponseFollowup::new()
          .allowed_mentions(CreateAllowedMentions::new())
          .ephemeral(true)
          .content(reason);
        command.create_followup(http, followup).await?;
        command.delete_response(http).await?;
      }
    }
    Ok(())
  }

  /// Routes `/quantum-emote` between `pair` and `talbot` subcommands.
  ///
  /// # Errors
  ///
  /// Returns catalog, preference, provider lookup, download or rendering failures. Invalid
  /// options, small pools, sidecar failures and rejected compositions are [`Draw::Failed`].
  async fn draw(
    &self,
    client: &QuantumClient,
    options: &[CommandDataOption],
    guild: Option<NonZeroU64>,
    user: Option<NonZeroU64>,
  ) -> Result<Draw> {
    match subcommand(options) {
      Some((TALBOT, args)) => self.draw_talbot(client, args, guild).await,
      Some((PAIR, args)) => self.draw_pair(client, args, guild, user).await,
      _ => Ok(Draw::Failed(
        "Choose a `/quantum-emote` subcommand: `pair` or `talbot`.".into(),
      )),
    }
  }

  /// Plans, samples and renders one Part I spectral Bell draw.
  ///
  /// # Errors
  ///
  /// Returns catalog, provider lookup, download or rendering failures.
  async fn draw_pair(
    &self,
    client: &QuantumClient,
    options: &[CommandDataOption],
    guild: Option<NonZeroU64>,
    user: Option<NonZeroU64>,
  ) -> Result<Draw> {
    let (steps, size) = match (
      bounded::<Steps>(options, "steps"),
      bounded::<Size>(options, "size"),
    ) {
      (Ok(steps), Ok(size)) => (steps, size),
      (Err(error), _) | (_, Err(error)) => return Ok(Draw::Failed(error.to_string())),
    };
    let metrics = self.application.metrics();
    let catalog = self.application.catalog(guild).await?;
    let pools = match Pools::new(&catalog) {
      Ok(pools) => pools,
      Err(error) => {
        metrics.quantum(QuantumOutcome::TooFew);
        return Ok(Draw::Failed(format!(
          "Cannot draw a quantum emote: {error}."
        )));
      }
    };
    let plan = Plan::new(pools, steps);
    let selection = match client
      .entangle(&plan.request())
      .await
      .and_then(|sample| plan.resolve(&sample))
    {
      Ok(selection) => selection,
      Err(error) => {
        metrics.quantum(outcome(error));
        return Ok(Draw::Failed(error.to_string()));
      }
    };
    metrics.quantum(QuantumOutcome::Sampled);
    let composition = self
      .application
      .compose_selected(SelectedRequest {
        emotes: &[selection.base(), selection.overlay()],
        user,
        scale: size.get(),
        cache: self.cache.as_ref(),
      })
      .await?;
    Ok(match composition {
      Answer::Image(image) => Draw::Drawn {
        bytes: image.bytes,
        filename: image.filename,
        diagram_png: None,
        caption: selection.to_string(),
      },
      Answer::Text(reason) => Draw::Failed(reason),
    })
  }

  /// Resolves one emote, fetches its thumbnail outside the sidecar call, and samples Talbot 2D.
  ///
  /// # Errors
  ///
  /// Returns catalog or thumbnail retrieval failures.
  async fn draw_talbot(
    &self,
    client: &QuantumClient,
    options: &[CommandDataOption],
    guild: Option<NonZeroU64>,
  ) -> Result<Draw> {
    let Some(query) = string(options, "emote") else {
      return Ok(Draw::Failed("Choose a catalog emote name.".into()));
    };
    let size = match bounded::<Size>(options, "size") {
      Ok(size) => size,
      Err(error) => return Ok(Draw::Failed(error.to_string())),
    };
    let mode = match string(options, "tau") {
      Some(raw) => match TalbotTau::parse(raw) {
        Ok(tau) => TalbotMode::Frame(tau),
        Err(msg) => return Ok(Draw::Failed(msg.into())),
      },
      None => TalbotMode::Sweep,
    };
    let diagram = match option(options, "diagram") {
      Some(&CommandDataOptionValue::Boolean(true)) => Diagram::Include,
      _ => Diagram::Omit,
    };
    let metrics = self.application.metrics();
    let catalog = self.application.catalog(guild).await?;
    let Some(emote) = find_emote(&catalog, query).cloned() else {
      return Ok(Draw::Failed(
        "Could not find an unambiguous emote matching that name in this catalog.".into(),
      ));
    };
    let thumbnails = match self
      .application
      .emote_thumbnails(
        std::slice::from_ref(&emote),
        size.get(),
        self.cache.as_ref(),
      )
      .await
    {
      Ok(thumbnails) => thumbnails,
      Err(error) if error.to_string() == RENDER_BUSY => {
        return Ok(Draw::Failed(RENDER_BUSY.into()));
      }
      Err(error) => return Err(error),
    };
    let sprite = thumbnails.first().and_then(Option::as_deref);
    let plan = TalbotPlan::new(
      emote.name.clone(),
      TalbotConfig {
        mode,
        bits: TALBOT_DEFAULT_BITS,
        diagram,
        size,
      },
    );
    let verified = match client
      .talbot(&plan.request(sprite))
      .await
      .and_then(|response| plan.resolve(response))
    {
      Ok(verified) => verified,
      Err(error) => {
        metrics.quantum(outcome(error));
        return Ok(Draw::Failed(error.to_string()));
      }
    };
    metrics.quantum(QuantumOutcome::Sampled);
    Ok(Draw::Drawn {
      bytes: verified.media().to_vec(),
      filename: verified.filename(),
      diagram_png: verified.diagram_png().map(<[u8]>::to_vec),
      caption: verified.to_string(),
    })
  }
}

/// Turns a finished, failed or timed-out draw into the reply, refusing images over `limit` bytes.
fn settle(result: Result<Result<Draw>, tokio::time::error::Elapsed>, limit: usize) -> Draw {
  match result {
    Ok(Ok(Draw::Drawn {
      bytes,
      diagram_png,
      ..
    })) if bytes.len() > limit || diagram_png.as_ref().is_some_and(|png| png.len() > limit) => {
      Draw::Failed(
        "The rendered image exceeds Discord's upload limit for this interaction. Try a smaller size."
          .into(),
      )
    }
    Ok(Ok(draw)) => draw,
    Ok(Err(error)) => {
      tracing::warn!(%error, message = "quantum emote request failed");
      let elapsed = error.is::<tokio::time::error::Elapsed>();
      Draw::Failed(if elapsed { TIMED_OUT } else { FAILED }.into())
    }
    Err(_) => Draw::Failed(TIMED_OUT.into()),
  }
}

/// Reads an optional integer option into its bounded type, defaulting when it is absent.
///
/// # Errors
///
/// Returns [`OutOfRange`] for a supplied value outside the type's bounds; it is never clamped.
fn bounded<T: Default + TryFrom<i64, Error = OutOfRange>>(
  options: &[CommandDataOption],
  name: &str,
) -> Result<T, OutOfRange> {
  match option(options, name) {
    Some(&CommandDataOptionValue::Integer(value)) => T::try_from(value),
    _ => Ok(T::default()),
  }
}

/// The metric label for a failed draw.
const fn outcome(error: QuantumError) -> QuantumOutcome {
  match error {
    QuantumError::Busy => QuantumOutcome::Busy,
    QuantumError::Unavailable => QuantumOutcome::Unavailable,
    QuantumError::Refused => QuantumOutcome::Refused,
    QuantumError::Exhausted => QuantumOutcome::Exhausted,
    QuantumError::Invalid => QuantumOutcome::Invalid,
  }
}

#[cfg(test)]
mod tests;
