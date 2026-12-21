//! `/robot-emote`: dispatches `classical` (deterministic) and `quantum` (GHZ-4 / Bell /
//! GM-QAOA-1 / Fejér nudge & park recovery) rollouts through the robotics and quantum sidecars.

use std::num::NonZeroU64;

use anyhow::Result;
use botge_app::{QuantumOutcome, RoboticsOutcome};
use botge_domain::emotes::{Emote, find_emote};
use botge_quantum::{
  Plan, Pools, QaoaPlan, QuadPlan, QuadPools, QuantumClient, QuantumError, Steps,
};
use botge_robotics::{
  Diagram, MAX_COLUMN_NUDGE_M, MAX_PARK_KICK_RAD_S, QuantumRolloutParams, QuantumTelemetryRequest,
  RenderMode, RoboticsClient, RoboticsError, RolloutConfig, RolloutPlan, Size, legal_pick_orders,
  plan_layout_with_nudges, schedule_joint_cost,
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
  option, string, subcommand,
};

/// The slash command name.
pub(super) const NAME: &str = "robot-emote";
/// Subcommand for deterministic compose rollouts.
pub(super) const CLASSICAL: &str = "classical";
/// Subcommand for quantum-coupled compose rollouts.
pub(super) const QUANTUM: &str = "quantum";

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

struct ParsedOptions {
  queries: Vec<String>,
  config: RolloutConfig,
}

struct ParsedQuantumOptions {
  queries: Option<Vec<String>>,
  pairs: i64,
  steps: Steps,
  config: RolloutConfig,
}

struct QuantumDraw {
  emotes: Vec<Emote>,
  circuit: &'static str,
  steps: Steps,
  disp_pair1: f64,
  disp_pair2: f64,
  disp_bases: f64,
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

  /// Dispatches `/robot-emote` to `classical` or `quantum`.
  ///
  /// # Errors
  ///
  /// Returns catalog, thumbnail, or timeout errors; user and sidecar failures become
  /// [`RoboticsReply::Failed`].
  async fn evaluate_robotics(
    &self,
    client: &RoboticsClient,
    options: &[CommandDataOption],
    guild: Option<NonZeroU64>,
    _user: Option<NonZeroU64>,
  ) -> Result<RoboticsReply> {
    match subcommand(options) {
      Some((CLASSICAL, args)) => self.evaluate_classical(client, args, guild).await,
      Some((QUANTUM, args)) => {
        let Some(quantum) = &self.quantum else {
          return Ok(RoboticsReply::Failed(
            "Quantum mode is unavailable because the quantum sidecar is not configured.".into(),
          ));
        };
        self.evaluate_quantum(client, quantum, args, guild).await
      }
      _ => Ok(RoboticsReply::Failed(
        "Choose a `/robot-emote` subcommand: `classical` or `quantum`.".into(),
      )),
    }
  }

  /// Runs a deterministic `/robot-emote classical` rollout.
  ///
  /// # Errors
  ///
  /// Returns catalog or thumbnail retrieval errors.
  async fn evaluate_classical(
    &self,
    client: &RoboticsClient,
    options: &[CommandDataOption],
    guild: Option<NonZeroU64>,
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
    self
      .execute_rollout(client, plan, emotes, parsed.config)
      .await
  }

  /// Runs a quantum-coupled `/robot-emote quantum` rollout.
  ///
  /// # Errors
  ///
  /// Returns catalog or thumbnail retrieval errors.
  async fn evaluate_quantum(
    &self,
    client: &RoboticsClient,
    quantum: &QuantumClient,
    options: &[CommandDataOption],
    guild: Option<NonZeroU64>,
  ) -> Result<RoboticsReply> {
    let parsed = match parse_quantum_options(options) {
      Ok(parsed) => parsed,
      Err(reason) => return Ok(RoboticsReply::Failed(reason)),
    };
    let metrics = self.application.metrics();
    let catalog = self.application.catalog(guild).await?;
    let draw = match draw_quantum_emotes(&catalog, quantum, &parsed, metrics).await {
      Ok(draw) => draw,
      Err(reply) => return Ok(reply),
    };
    let params = match build_quantum_params(quantum, &draw, metrics).await {
      Ok(params) => params,
      Err(reply) => return Ok(reply),
    };
    let plan = match RolloutPlan::new_quantum(draw.emotes.clone(), parsed.config, params) {
      Ok(plan) => plan,
      Err(error) => {
        metrics.robotics(outcome_metric(error));
        return Ok(RoboticsReply::Failed(error.to_string()));
      }
    };
    self
      .execute_rollout(client, plan, draw.emotes, parsed.config)
      .await
  }

  /// Fetches thumbnails under the render permit, calls the robotics sidecar, and verifies it.
  ///
  /// # Errors
  ///
  /// Returns unexpected thumbnail retrieval errors.
  async fn execute_rollout(
    &self,
    client: &RoboticsClient,
    plan: RolloutPlan,
    emotes: Vec<Emote>,
    config: RolloutConfig,
  ) -> Result<RoboticsReply> {
    let metrics = self.application.metrics();
    let thumbnails = match self
      .application
      .emote_thumbnails(&emotes, config.size.get(), self.cache.as_ref())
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
    let filename = if config.mode.animate() {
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

/// Resolves user-supplied emotes with a Bell-Fejér draw or samples entangled emotes from Q#.
///
/// # Errors
///
/// Returns [`RoboticsReply::Failed`] when names are ambiguous, pools are too small, or Q# fails.
async fn draw_quantum_emotes(
  catalog: &botge_app::Catalog,
  quantum: &QuantumClient,
  parsed: &ParsedQuantumOptions,
  metrics: &botge_app::Metrics,
) -> Result<QuantumDraw, RoboticsReply> {
  if let Some(queries) = &parsed.queries {
    let Some(emotes) = resolve_emotes(catalog, queries) else {
      return Err(RoboticsReply::Failed(
        "Could not find an unambiguous emote matching that name in this catalog.".into(),
      ));
    };
    // Custom emotes still pull Fejér displacements from Q# (no classical RNG fallback).
    let pools = Pools::new(catalog).map_err(|error| {
      metrics.quantum(QuantumOutcome::TooFew);
      RoboticsReply::Failed(format!("Cannot run quantum rollout: {error}."))
    })?;
    let plan = Plan::new(pools, parsed.steps);
    let selection = match quantum
      .entangle(&plan.request())
      .await
      .and_then(|sample| plan.resolve(&sample))
    {
      Ok(selection) => selection,
      Err(error) => {
        metrics.quantum(quantum_outcome(error));
        return Err(RoboticsReply::Failed(error.to_string()));
      }
    };
    metrics.quantum(QuantumOutcome::Sampled);
    let disp = selection.displacement();
    return Ok(QuantumDraw {
      emotes,
      circuit: "Bell-Fejér",
      steps: parsed.steps,
      disp_pair1: disp,
      disp_pair2: -disp,
      disp_bases: disp,
    });
  }
  if parsed.pairs == 1 {
    let pools = Pools::new(catalog).map_err(|error| {
      metrics.quantum(QuantumOutcome::TooFew);
      RoboticsReply::Failed(format!("Cannot draw a quantum pair: {error}."))
    })?;
    let plan = Plan::new(pools, parsed.steps);
    let selection = match quantum
      .entangle(&plan.request())
      .await
      .and_then(|sample| plan.resolve(&sample))
    {
      Ok(selection) => selection,
      Err(error) => {
        metrics.quantum(quantum_outcome(error));
        return Err(RoboticsReply::Failed(error.to_string()));
      }
    };
    metrics.quantum(QuantumOutcome::Sampled);
    let disp = selection.displacement();
    return Ok(QuantumDraw {
      emotes: vec![selection.base().clone(), selection.overlay().clone()],
      circuit: "Bell",
      steps: parsed.steps,
      disp_pair1: disp,
      disp_pair2: -disp,
      disp_bases: disp,
    });
  }
  let pools = QuadPools::new(catalog).map_err(|error| {
    metrics.quantum(QuantumOutcome::TooFew);
    RoboticsReply::Failed(format!("Cannot draw a quantum quad: {error}."))
  })?;
  let plan = QuadPlan::new(pools, parsed.steps);
  let selection = match quantum
    .entangle_quad(&plan.request())
    .await
    .and_then(|sample| plan.resolve(&sample))
  {
    Ok(selection) => selection,
    Err(error) => {
      metrics.quantum(quantum_outcome(error));
      return Err(RoboticsReply::Failed(error.to_string()));
    }
  };
  metrics.quantum(QuantumOutcome::Sampled);
  Ok(QuantumDraw {
    emotes: selection.emotes().into_iter().cloned().collect(),
    circuit: "GHZ-4",
    steps: parsed.steps,
    disp_pair1: selection.displacement_pair1(),
    disp_pair2: selection.displacement_pair2(),
    disp_bases: selection.displacement_bases(),
  })
}

/// Computes Fejér nudges, park kick, and GM-QAOA-1 pick order for a quantum rollout.
///
/// # Errors
///
/// Returns [`RoboticsReply::Failed`] when layout, cost computation, or QAOA sampling fails.
async fn build_quantum_params(
  quantum: &QuantumClient,
  draw: &QuantumDraw,
  metrics: &botge_app::Metrics,
) -> Result<QuantumRolloutParams, RoboticsReply> {
  let overlays: Vec<bool> = draw.emotes.iter().map(|e| e.overlaying).collect();
  let (num_columns, _base_slots) = plan_layout_with_nudges(&overlays, None)
    .map_err(|_error| RoboticsReply::Failed(FAILED.into()))?;
  let raw_disps = [
    draw.disp_pair1,
    draw.disp_pair2,
    draw.disp_bases,
    -draw.disp_bases,
  ];
  let column_nudges_m: Vec<f64> = (0..usize::from(num_columns))
    .map(|col| raw_disps.get(col).copied().unwrap_or(0.0) * MAX_COLUMN_NUDGE_M)
    .collect();
  let park_kick_rad_s = [
    draw.disp_pair1 * MAX_PARK_KICK_RAD_S,
    draw.disp_pair2 * MAX_PARK_KICK_RAD_S,
  ];
  let (_cols, nudged_slots) = plan_layout_with_nudges(&overlays, Some(&column_nudges_m))
    .map_err(|_error| RoboticsReply::Failed(FAILED.into()))?;
  let orders =
    legal_pick_orders(&overlays).map_err(|_error| RoboticsReply::Failed(FAILED.into()))?;
  let (pick_order, qaoa_cost, uniform_mean_cost) = if orders.len() >= 2 {
    let mut costs = Vec::with_capacity(orders.len());
    for order in &orders {
      let cost = schedule_joint_cost(&nudged_slots, order)
        .map_err(|error| RoboticsReply::Failed(error.to_string()))?;
      costs.push(cost);
    }
    let plan = match QaoaPlan::new(costs) {
      Ok(plan) => plan,
      Err(error) => {
        metrics.quantum(quantum_outcome(error));
        return Err(RoboticsReply::Failed(error.to_string()));
      }
    };
    let selection = match quantum
      .qaoa_schedule(&plan.request())
      .await
      .and_then(|sample| plan.resolve(sample))
    {
      Ok(selection) => selection,
      Err(error) => {
        metrics.quantum(quantum_outcome(error));
        return Err(RoboticsReply::Failed(error.to_string()));
      }
    };
    metrics.quantum(QuantumOutcome::Sampled);
    let chosen = orders
      .get(selection.schedule_index())
      .cloned()
      .ok_or_else(|| RoboticsReply::Failed(RoboticsError::Invalid.to_string()))?;
    (
      chosen,
      Some(selection.cost()),
      Some(selection.uniform_mean_cost()),
    )
  } else {
    let chosen = orders
      .into_iter()
      .next()
      .ok_or_else(|| RoboticsReply::Failed(RoboticsError::Invalid.to_string()))?;
    (chosen, None, None)
  };
  let column_nudges_mm = column_nudges_m.iter().map(|dx| dx * 1000.0).collect();
  Ok(QuantumRolloutParams {
    pick_order: pick_order.clone(),
    column_nudges_m,
    park_kick_rad_s,
    telemetry: QuantumTelemetryRequest {
      circuit: draw.circuit.to_owned(),
      steps: draw.steps.get(),
      pick_order,
      qaoa_cost,
      uniform_mean_cost,
      column_nudges_mm,
      park_kick_rad_s,
    },
  })
}

/// Plans the rollout, recording an invalid list on the robotics counter.
///
/// # Errors
///
/// Returns [`RoboticsReply::Failed`] when the emote list cannot be laid out.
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
/// Returns [`RoboticsReply::Failed`] when thumbnail count mismatches the plan.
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

/// Reads the shared `size`, `animate`, and `diagram` options.
///
/// # Errors
///
/// Returns a user-facing validation message when `size` is out of range.
fn parse_common_config(options: &[CommandDataOption]) -> Result<RolloutConfig, String> {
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
  Ok(RolloutConfig {
    size,
    mode,
    diagram,
  })
}

/// Parses `/robot-emote classical` options into a rollout plan configuration.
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
  Ok(ParsedOptions {
    queries,
    config: parse_common_config(options)?,
  })
}

/// Parses `/robot-emote quantum` options.
///
/// # Errors
///
/// Returns a user-facing validation message on conflicting or out-of-range options.
fn parse_quantum_options(options: &[CommandDataOption]) -> Result<ParsedQuantumOptions, String> {
  let raw_emotes = string(options, "emotes");
  let pairs_opt = match option(options, "pairs") {
    Some(&CommandDataOptionValue::Integer(value)) => Some(value),
    _ => None,
  };
  if raw_emotes.is_some() && pairs_opt.is_some() {
    return Err("Pass either `emotes` or `pairs`, not both.".into());
  }
  let queries = if let Some(input) = raw_emotes {
    let list: Vec<String> = input.split_whitespace().map(str::to_owned).collect();
    if !(1..=4).contains(&list.len()) {
      return Err("Choose between 1 and 4 emotes.".into());
    }
    Some(list)
  } else {
    None
  };
  let pairs @ (1 | 2) = pairs_opt.unwrap_or(2) else {
    return Err("Choose pairs as 1 or 2.".into());
  };
  let steps = match option(options, "steps") {
    Some(&CommandDataOptionValue::Integer(value)) => {
      Steps::try_from(value).map_err(|error| error.to_string())?
    }
    _ => Steps::default(),
  };
  Ok(ParsedQuantumOptions {
    queries,
    pairs,
    steps,
    config: parse_common_config(options)?,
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

const fn quantum_outcome(error: QuantumError) -> QuantumOutcome {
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
