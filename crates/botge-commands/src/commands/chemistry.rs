//! `/react-emote`: reacts two catalog emotes in the `RDKit` sidecar and renders the result.
//!
//! Exists only when `BOTGE_CHEMISTRY_URL` configures a [`ChemistryClient`]. Exposes `classical`
//! (both reactants required) and, when `BOTGE_QUANTUM_URL` is configured, `quantum` (both
//! reactants optional, using 5-qubit Grover partner search over the 32-substrate compatibility
//! bitmask and a 4-qubit Trotterized Hückel π-electron density overlay). Defers first, queries
//! sidecars outside the render permit, and renders the projected `(base, overlay)` pair through
//! [`botge_app::Application::compose_selected`], optionally attaching the dark-mode 2D skeletal
//! reaction PNG in a follow-up reply to the emote message (falling back to an interaction followup
//! when channel messages are unavailable). Incompatible pairs and sidecar failures delete the
//! deferred placeholder before sending an ephemeral explanation with zero classical RNG fallback.

use std::num::NonZeroU64;

use anyhow::Result;
use botge_app::{ChemistryOutcome, QuantumOutcome, SelectedRequest};
use botge_chemistry::{
  ATLAS_SIZE, AtlasIndex, ChemError, ChemistryClient, Condition, Diagram, Outcome, Plan, Pools,
  QuantumHuckelRequest, Size, compat_mask, huckel_params, huckel_spectrum, substrate_index,
};
use botge_domain::emotes::{Emote, find_emote};
use botge_quantum::{
  GroverMaskPlan, HUCKEL_DEFAULT_SHOTS, HUCKEL_MAX_TROTTER_STEPS, Huckel4Plan, QuantumClient,
  QuantumError,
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
  option, persona, string, subcommand,
};

/// The slash command name.
pub(super) const NAME: &str = "react-emote";
/// Subcommand for deterministic chemistry reactions with both reactants required.
pub(super) const CLASSICAL: &str = "classical";
/// Subcommand for Grover-5 partner search and Hückel-4 π-electron density overlays.
pub(super) const QUANTUM: &str = "quantum";

const DEFAULT_TROTTER_STEPS: u8 = 2;
const HUCKEL_DT: f64 = 0.75;
const HUCKEL_LABEL: &str = "Q# Huckel-4";

struct QuantumOptions<'a> {
  query_a: Option<&'a str>,
  query_b: Option<&'a str>,
  condition: Condition,
  trotter_steps: u8,
  size: Size,
  diagram: Diagram,
}

struct QuantumReactants<'a> {
  emote_a: &'a Emote,
  emote_b: &'a Emote,
  sub_a: AtlasIndex,
  sub_b: AtlasIndex,
  grover_calls: u8,
}

/// How one chemistry request ended.
#[derive(Debug)]
enum Reaction {
  /// Rendered emote bytes, optional 2D skeletal PNG, and reaction caption.
  Reacted {
    bytes: Vec<u8>,
    filename: &'static str,
    diagram_png: Option<Vec<u8>>,
    caption: String,
  },
  /// Why no emote was produced, shown ephemerally to the requester.
  Failed(String),
}

impl Commands {
  /// Answers a deferred `/react-emote` interaction.
  ///
  /// # Errors
  ///
  /// Returns Discord HTTP errors while editing, deleting, or following up on the reply.
  pub(super) async fn respond_chemistry(
    &self,
    http: &Http,
    command: &CommandInteraction,
    client: &ChemistryClient,
  ) -> Result<()> {
    let guild = command
      .guild_id
      .and_then(|guild| NonZeroU64::new(guild.get()));
    let user = NonZeroU64::new(command.user.id.get());
    let reaction = settle(
      tokio::time::timeout(
        DEADLINE,
        self.react(client, &command.data.options, guild, user),
      )
      .await,
      command.attachment_size_limit as usize,
    );
    match reaction {
      Reaction::Reacted {
        bytes,
        filename,
        diagram_png,
        caption,
      } => {
        let response = EditInteractionResponse::new()
          .allowed_mentions(CreateAllowedMentions::new())
          .content(persona::calm(caption))
          .new_attachment(CreateAttachment::bytes(bytes, filename));
        let message = command.edit_response(http, response).await?;
        if let Some(png) = diagram_png {
          let reply = CreateMessage::new()
            .reference_message(&message)
            .allowed_mentions(CreateAllowedMentions::new().replied_user(false))
            .add_file(CreateAttachment::bytes(png.clone(), "reaction.png"));
          if command.channel_id.send_message(http, reply).await.is_err() {
            let followup = CreateInteractionResponseFollowup::new()
              .allowed_mentions(CreateAllowedMentions::new())
              .add_file(CreateAttachment::bytes(png, "reaction.png"));
            command.create_followup(http, followup).await?;
          }
        }
      }
      Reaction::Failed(reason) => {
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

  /// Dispatches `/react-emote` to `classical` or `quantum`.
  ///
  /// # Errors
  ///
  /// Returns catalog, lookup, or rendering errors; invalid options and sidecar failures map to
  /// [`Reaction::Failed`].
  async fn react(
    &self,
    client: &ChemistryClient,
    options: &[CommandDataOption],
    guild: Option<NonZeroU64>,
    user: Option<NonZeroU64>,
  ) -> Result<Reaction> {
    match subcommand(options) {
      Some((CLASSICAL, args)) => self.react_classical(client, args, guild, user).await,
      Some((QUANTUM, args)) => {
        let Some(quantum) = &self.quantum else {
          return Ok(Reaction::Failed(
            "Quantum mode isn't available right now because the quantum sidecar isn't configured..."
              .into(),
          ));
        };
        self.react_quantum(client, quantum, args, guild, user).await
      }
      _ => Ok(Reaction::Failed(
        "Choose a `/react-emote` subcommand: `classical` or `quantum`...".into(),
      )),
    }
  }

  /// Runs a deterministic `/react-emote classical` reaction.
  ///
  /// # Errors
  ///
  /// Returns catalog, lookup, or rendering errors.
  async fn react_classical(
    &self,
    client: &ChemistryClient,
    options: &[CommandDataOption],
    guild: Option<NonZeroU64>,
    user: Option<NonZeroU64>,
  ) -> Result<Reaction> {
    let (query_a, query_b, condition, size, diagram) = match parse_options(options) {
      Ok(parsed) => parsed,
      Err(reason) => return Ok(Reaction::Failed(reason)),
    };

    let catalog = self.application.catalog(guild).await?;
    let Some(emote_a) = find_emote(&catalog, query_a) else {
      return Ok(Reaction::Failed(not_found(query_a)));
    };
    let Some(emote_b) = find_emote(&catalog, query_b) else {
      return Ok(Reaction::Failed(not_found(query_b)));
    };
    let pools = match Pools::new(&catalog) {
      Ok(pools) => pools,
      Err(error) => {
        self
          .application
          .metrics()
          .chemistry(ChemistryOutcome::TooFew);
        return Ok(Reaction::Failed(format!(
          "Cannot run an emote reaction: {error}."
        )));
      }
    };
    let plan = Plan::new(pools, emote_a, emote_b, condition, diagram);
    self.execute_plan(client, plan, size, user).await
  }

  /// Runs a `/react-emote quantum` reaction with Grover-5 search and Hückel-4 densities.
  ///
  /// # Errors
  ///
  /// Returns catalog, lookup, or rendering errors.
  async fn react_quantum(
    &self,
    client: &ChemistryClient,
    quantum: &QuantumClient,
    options: &[CommandDataOption],
    guild: Option<NonZeroU64>,
    user: Option<NonZeroU64>,
  ) -> Result<Reaction> {
    let parsed = match parse_quantum_options(options) {
      Ok(parsed) => parsed,
      Err(reason) => return Ok(Reaction::Failed(reason)),
    };
    let metrics = self.application.metrics();
    let catalog = self.application.catalog(guild).await?;
    let pools = match Pools::new(&catalog) {
      Ok(pools) => pools,
      Err(error) => {
        metrics.chemistry(ChemistryOutcome::TooFew);
        return Ok(Reaction::Failed(format!(
          "Cannot run an emote reaction: {error}."
        )));
      }
    };
    let picked = match select_quantum_reactants(
      &catalog,
      quantum,
      parsed.query_a,
      parsed.query_b,
      parsed.condition,
      metrics,
    )
    .await
    {
      Ok(picked) => picked,
      Err(reason) => return Ok(Reaction::Failed(reason)),
    };

    let (alphas, betas) = huckel_params(picked.sub_a, picked.sub_b);
    let huckel_plan = match Huckel4Plan::new(
      alphas,
      betas,
      HUCKEL_DT,
      parsed.trotter_steps,
      HUCKEL_DEFAULT_SHOTS,
    ) {
      Ok(plan) => plan,
      Err(error) => {
        metrics.quantum(quantum_outcome_metric(error));
        return Ok(Reaction::Failed(error.to_string()));
      }
    };
    let site_densities = match quantum
      .huckel4(&huckel_plan.request())
      .await
      .and_then(|sample| huckel_plan.resolve(sample))
    {
      Ok(densities) => densities,
      Err(error) => {
        metrics.quantum(quantum_outcome_metric(error));
        return Ok(Reaction::Failed(error.to_string()));
      }
    };
    metrics.quantum(QuantumOutcome::Sampled);

    let spectrum = huckel_spectrum(picked.sub_a, picked.sub_b);
    let note = if picked.grover_calls > 0 {
      format!(
        "Grover-5 ({} draws) + Hückel-4 (s={}, Δε={:.2}|β|)",
        picked.grover_calls, parsed.trotter_steps, spectrum.homo_lumo_gap
      )
    } else {
      format!(
        "Hückel-4 (s={}, Δε={:.2}|β|)",
        parsed.trotter_steps, spectrum.homo_lumo_gap
      )
    };
    let plan = Plan::new(
      pools,
      picked.emote_a,
      picked.emote_b,
      parsed.condition,
      parsed.diagram,
    )
    .with_quantum_huckel(QuantumHuckelRequest {
      circuit_label: HUCKEL_LABEL.into(),
      trotter_steps: parsed.trotter_steps,
      site_densities,
      homo_lumo_gap: Some(spectrum.homo_lumo_gap),
    })
    .with_quantum_note(note);
    self.execute_plan(client, plan, parsed.size, user).await
  }

  /// Sends a planned request to the chemistry sidecar and renders the projected pair.
  ///
  /// # Errors
  ///
  /// Returns composition or rendering errors.
  async fn execute_plan(
    &self,
    client: &ChemistryClient,
    plan: Plan<'_>,
    size: Size,
    user: Option<NonZeroU64>,
  ) -> Result<Reaction> {
    let metrics = self.application.metrics();
    let outcome = match client
      .react(&plan.request())
      .await
      .and_then(|response| plan.resolve(response))
    {
      Ok(outcome) => outcome,
      Err(error) => {
        metrics.chemistry(outcome_metric(error));
        return Ok(Reaction::Failed(error.to_string()));
      }
    };

    let selection = match outcome {
      Outcome::Reacted(selection) => selection,
      Outcome::NoReaction(report) => {
        metrics.chemistry(ChemistryOutcome::NoReaction);
        return Ok(Reaction::Failed(report.to_string()));
      }
    };
    metrics.chemistry(ChemistryOutcome::Reacted);
    let caption = selection.to_string();
    let diagram_png = selection.diagram_png().map(<[u8]>::to_vec);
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
      Answer::Image(image) => Reaction::Reacted {
        bytes: image.bytes,
        filename: image.filename,
        diagram_png,
        caption,
      },
      Answer::Text(reason) => Reaction::Failed(reason),
    })
  }
}

fn not_found(query: &str) -> String {
  format!(
    "Could not find an unambiguous emote matching `{}` in this catalog.",
    query.replace('`', ""),
  )
}

fn bucket_catalog(catalog: &botge_app::Catalog) -> ([Vec<&Emote>; ATLAS_SIZE as usize], u32) {
  let mut buckets: [Vec<&Emote>; ATLAS_SIZE as usize] = std::array::from_fn(|_| Vec::new());
  let mut present_mask = 0_u32;
  for emote in catalog {
    let idx = substrate_index(&emote.id).get();
    #[expect(
      clippy::indexing_slicing,
      reason = "AtlasIndex is strictly below ATLAS_SIZE (32)"
    )]
    buckets[usize::from(idx)].push(emote);
    present_mask |= 1_u32 << idx;
  }
  for bucket in &mut buckets {
    bucket.sort_by(|left, right| {
      left
        .name
        .to_ascii_lowercase()
        .cmp(&right.name.to_ascii_lowercase())
        .then_with(|| left.id.cmp(&right.id))
    });
  }
  (buckets, present_mask)
}

fn bucket_mask(len: usize, exclude_slot: Option<usize>) -> u32 {
  let capped = len.min(usize::from(ATLAS_SIZE));
  let mut mask = if capped == usize::from(ATLAS_SIZE) {
    u32::MAX
  } else {
    (1_u32 << capped) - 1
  };
  if let Some(slot) = exclude_slot
    && slot < capped
  {
    mask &= !(1_u32 << slot);
  }
  mask
}

/// Shared state for Grover-5 partner selection across the 32 substrate buckets.
struct BucketSearch<'a, 's> {
  quantum: &'s QuantumClient,
  buckets: [Vec<&'a Emote>; ATLAS_SIZE as usize],
  present_mask: u32,
  condition: Condition,
  metrics: &'s botge_app::Metrics,
  grover_calls: u8,
}

impl<'a, 's> BucketSearch<'a, 's> {
  fn new(
    catalog: &'a botge_app::Catalog,
    quantum: &'s QuantumClient,
    condition: Condition,
    metrics: &'s botge_app::Metrics,
  ) -> Self {
    let (buckets, present_mask) = bucket_catalog(catalog);
    Self {
      quantum,
      buckets,
      present_mask,
      condition,
      metrics,
      grover_calls: 0,
    }
  }

  fn active_a_mask(&self) -> u32 {
    let mut mask_a = 0_u32;
    for sub in (0..ATLAS_SIZE).filter_map(AtlasIndex::from_index) {
      let idx = sub.get();
      if (self.present_mask & (1_u32 << idx)) != 0
        && (compat_mask(sub, self.condition) & self.present_mask) != 0
      {
        mask_a |= 1_u32 << idx;
      }
    }
    mask_a
  }

  /// Samples one set bit of `mask` using Q# Grover-5.
  ///
  /// # Errors
  ///
  /// Returns a safe user-facing error if `mask` is empty or the quantum sidecar fails.
  async fn grover_pick(&self, mask: u32) -> std::result::Result<u8, String> {
    let plan = GroverMaskPlan::new(mask).map_err(|error| {
      self.metrics.quantum(quantum_outcome_metric(error));
      error.to_string()
    })?;
    let index = self
      .quantum
      .grover_mask(&plan.request())
      .await
      .and_then(|sample| plan.resolve(sample))
      .map_err(|error| {
        self.metrics.quantum(quantum_outcome_metric(error));
        error.to_string()
      })?;
    self.metrics.quantum(QuantumOutcome::Sampled);
    Ok(index)
  }

  /// Picks one emote from substrate bucket `sub`, drawing via Grover-5 when multiple slots exist.
  ///
  /// # Errors
  ///
  /// Returns a safe user-facing error if the bucket is empty or the quantum sidecar fails.
  async fn pick_from_bucket(
    &mut self,
    sub: AtlasIndex,
    exclude_id: Option<&str>,
  ) -> std::result::Result<&'a Emote, String> {
    #[expect(
      clippy::indexing_slicing,
      reason = "AtlasIndex is strictly below ATLAS_SIZE (32)"
    )]
    let bucket = &self.buckets[usize::from(sub.get())];
    let exclude_slot = exclude_id
      .filter(|_| bucket.len() >= 2)
      .and_then(|id| bucket.iter().position(|emote| emote.id == id));
    let mask = bucket_mask(bucket.len(), exclude_slot);
    let chosen_slot = if mask.count_ones() <= 1 {
      usize::try_from(mask.trailing_zeros()).unwrap_or(0)
    } else {
      self.grover_calls = self.grover_calls.saturating_add(1);
      usize::from(self.grover_pick(mask).await?)
    };
    bucket
      .get(chosen_slot)
      .copied()
      .ok_or_else(|| "Selected reactant bucket was empty.".to_owned())
  }

  /// Samples one compatible substrate index from `mask` via Grover-5.
  ///
  /// # Errors
  ///
  /// Returns a safe user-facing error if `mask` is empty or the quantum sidecar fails.
  async fn grover_substrate(&self, mask: u32) -> std::result::Result<AtlasIndex, String> {
    let raw = self.grover_pick(mask).await?;
    AtlasIndex::from_index(u16::from(raw)).ok_or_else(|| QuantumError::Invalid.to_string())
  }

  /// Samples a compatible partner substrate and emote for `known_sub`.
  ///
  /// # Errors
  ///
  /// Returns a safe user-facing error if no partner exists or the quantum sidecar fails.
  async fn pick_partner(
    &mut self,
    known_sub: AtlasIndex,
    known_id: &str,
  ) -> std::result::Result<(&'a Emote, AtlasIndex), String> {
    let partner_mask = compat_mask(known_sub, self.condition) & self.present_mask;
    if partner_mask == 0 {
      return Err(format!(
        "No catalog emote is chemically compatible with {} under `{}`.",
        known_sub.info().name,
        self.condition
      ));
    }
    self.grover_calls = self.grover_calls.saturating_add(1);
    let sub = self.grover_substrate(partner_mask).await?;
    let emote = self.pick_from_bucket(sub, Some(known_id)).await?;
    Ok((emote, sub))
  }
}

/// Resolves supplied reactants and samples any omitted side via Grover-5.
///
/// # Errors
///
/// Returns a user-facing message when a name is missing, no compatible partner exists, or Q# fails.
async fn select_quantum_reactants<'a>(
  catalog: &'a botge_app::Catalog,
  quantum: &QuantumClient,
  query_a: Option<&str>,
  query_b: Option<&str>,
  condition: Condition,
  metrics: &botge_app::Metrics,
) -> std::result::Result<QuantumReactants<'a>, String> {
  if let (Some(qa), Some(qb)) = (query_a, query_b) {
    let emote_a = find_emote(catalog, qa).ok_or_else(|| not_found(qa))?;
    let emote_b = find_emote(catalog, qb).ok_or_else(|| not_found(qb))?;
    return Ok(QuantumReactants {
      sub_a: substrate_index(&emote_a.id),
      sub_b: substrate_index(&emote_b.id),
      emote_a,
      emote_b,
      grover_calls: 0,
    });
  }
  let mut search = BucketSearch::new(catalog, quantum, condition, metrics);
  match (query_a, query_b) {
    (Some(qa), None) => {
      let emote_a = find_emote(catalog, qa).ok_or_else(|| not_found(qa))?;
      let sub_a = substrate_index(&emote_a.id);
      let (emote_b, sub_b) = search.pick_partner(sub_a, &emote_a.id).await?;
      Ok(QuantumReactants {
        emote_a,
        emote_b,
        sub_a,
        sub_b,
        grover_calls: search.grover_calls,
      })
    }
    (None, Some(qb)) => {
      let emote_b = find_emote(catalog, qb).ok_or_else(|| not_found(qb))?;
      let sub_b = substrate_index(&emote_b.id);
      let (emote_a, sub_a) = search.pick_partner(sub_b, &emote_b.id).await?;
      Ok(QuantumReactants {
        emote_a,
        emote_b,
        sub_a,
        sub_b,
        grover_calls: search.grover_calls,
      })
    }
    _ => {
      let mask_a = search.active_a_mask();
      if mask_a == 0 {
        return Err(format!(
          "No compatible pair of catalog emotes exists under `{condition}`."
        ));
      }
      search.grover_calls = search.grover_calls.saturating_add(1);
      let sub_a = search.grover_substrate(mask_a).await?;
      let emote_a = search.pick_from_bucket(sub_a, None).await?;
      let (emote_b, sub_b) = search.pick_partner(sub_a, &emote_a.id).await?;
      Ok(QuantumReactants {
        emote_a,
        emote_b,
        sub_a,
        sub_b,
        grover_calls: search.grover_calls,
      })
    }
  }
}

/// Parses shared `condition`, `size`, and `diagram` options.
///
/// # Errors
///
/// Returns a user-facing validation message when `condition` or `size` is invalid.
fn parse_common(
  options: &[CommandDataOption],
) -> std::result::Result<(Condition, Size, Diagram), String> {
  let condition = match string(options, "condition") {
    Some(raw) => Condition::parse_option(raw)
      .ok_or_else(|| "Choose `condition` from auto, heat, acid, base, or palladium.".to_owned())?,
    None => Condition::Auto,
  };
  let size = match option(options, "size") {
    Some(&CommandDataOptionValue::Integer(value)) => {
      Size::try_from(value).map_err(|error| error.to_string())?
    }
    _ => Size::default(),
  };
  let diagram = match option(options, "diagram") {
    Some(&CommandDataOptionValue::Boolean(false)) => Diagram::Omit,
    _ => Diagram::Include,
  };
  Ok((condition, size, diagram))
}

/// Parses `/react-emote classical` slash command options into validated inputs.
///
/// # Errors
///
/// Returns a user-facing validation message when a reactant, condition, or size is invalid.
fn parse_options(
  options: &[CommandDataOption],
) -> std::result::Result<(&str, &str, Condition, Size, Diagram), String> {
  let Some(query_a) = string(options, "reactant_a") else {
    return Err("Choose two emotes (`reactant_a` and `reactant_b`) to react.".into());
  };
  let Some(query_b) = string(options, "reactant_b") else {
    return Err("Choose two emotes (`reactant_a` and `reactant_b`) to react.".into());
  };
  let (condition, size, diagram) = parse_common(options)?;
  Ok((query_a, query_b, condition, size, diagram))
}

/// Parses `/react-emote quantum` slash command options into validated inputs.
///
/// # Errors
///
/// Returns a user-facing validation message when `trotter_steps`, `condition`, or `size` is invalid.
fn parse_quantum_options(
  options: &[CommandDataOption],
) -> std::result::Result<QuantumOptions<'_>, String> {
  let query_a = string(options, "reactant_a").filter(|raw| !raw.trim().is_empty());
  let query_b = string(options, "reactant_b").filter(|raw| !raw.trim().is_empty());
  let trotter_steps = match option(options, "trotter_steps") {
    Some(&CommandDataOptionValue::Integer(value)) => u8::try_from(value)
      .ok()
      .filter(|steps| (1..=HUCKEL_MAX_TROTTER_STEPS).contains(steps))
      .ok_or_else(|| "Choose `trotter_steps` from 1 to 4.".to_owned())?,
    _ => DEFAULT_TROTTER_STEPS,
  };
  let (condition, size, diagram) = parse_common(options)?;
  Ok(QuantumOptions {
    query_a,
    query_b,
    condition,
    trotter_steps,
    size,
    diagram,
  })
}

fn settle(result: Result<Result<Reaction>, tokio::time::error::Elapsed>, limit: usize) -> Reaction {
  match result {
    Ok(Ok(Reaction::Reacted {
      bytes,
      diagram_png,
      ..
    })) if bytes.len() > limit || diagram_png.as_ref().is_some_and(|png| png.len() > limit) => {
      Reaction::Failed(
        "The rendered emote or reaction diagram exceeds Discord's upload limit. Try a smaller size or set `diagram` to false."
          .into(),
      )
    }
    Ok(Ok(reaction)) => reaction,
    Ok(Err(error)) => {
      tracing::warn!(%error, message = "chemistry emote request failed");
      let elapsed = error.is::<tokio::time::error::Elapsed>();
      Reaction::Failed(if elapsed { TIMED_OUT } else { FAILED }.into())
    }
    Err(_) => Reaction::Failed(TIMED_OUT.into()),
  }
}

const fn outcome_metric(error: ChemError) -> ChemistryOutcome {
  match error {
    ChemError::Busy => ChemistryOutcome::Busy,
    ChemError::Unavailable => ChemistryOutcome::Unavailable,
    ChemError::Refused => ChemistryOutcome::Refused,
    ChemError::Invalid => ChemistryOutcome::Invalid,
  }
}

const fn quantum_outcome_metric(error: QuantumError) -> QuantumOutcome {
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
