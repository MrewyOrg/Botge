//! Rollout planning and Discord caption formatting for `/orbit-emote`.

use core::fmt;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use botge_domain::emotes::Emote;

use crate::{
  Diagram, MAX_TOKENS, MIN_TOKENS, NUM_BODIES, OrbitalError, RenderMode, Scenario, Size,
  physics::verify_and_decode_media,
  types::{OrbitalItemRequest, OrbitalRolloutRequest, OrbitalRolloutResponse, decode_diagram},
};

/// Maximum emote name length accepted by the orbital sidecar.
const MAX_ITEM_NAME_LEN: usize = 100;

/// Output options for one `/orbit-emote` rollout.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RolloutConfig {
  /// Certified deterministic scenario to integrate.
  pub scenario: Scenario,
  /// Output resolution tier (`1..=4`, default `2`).
  pub size: Size,
  /// Animated WebP or still 5-panel PNG strip.
  pub mode: RenderMode,
  /// Whether the 3-panel telemetry PNG was requested.
  pub diagram: Diagram,
}

/// Groups token indices into exactly 3 base bodies with trailing overlay stacks.
///
/// # Errors
///
/// Returns [`OrbitalError::Invalid`] if the token count is outside `3..=6`, the first token is an
/// overlay, or the number of base (non-overlay) bodies is not exactly 3.
pub fn resolve_tokens(overlays: &[bool]) -> Result<Vec<Vec<usize>>, OrbitalError> {
  if !(MIN_TOKENS..=MAX_TOKENS).contains(&overlays.len()) || overlays.first().copied() == Some(true)
  {
    return Err(OrbitalError::Invalid);
  }
  let mut groups: Vec<Vec<usize>> = Vec::with_capacity(NUM_BODIES);
  for (index, &is_overlay) in overlays.iter().enumerate() {
    if is_overlay {
      if let Some(last) = groups.last_mut() {
        last.push(index);
      }
    } else {
      groups.push(vec![index]);
    }
  }
  if groups.len() != NUM_BODIES {
    return Err(OrbitalError::Invalid);
  }
  Ok(groups)
}

/// Plans one chaotic three-body rollout and verifies the sidecar reply before sending.
#[derive(Clone, Debug)]
pub struct RolloutPlan {
  emotes: Vec<Emote>,
  config: RolloutConfig,
  overlay_count: usize,
}

impl RolloutPlan {
  /// Builds a plan from catalog emotes in token order.
  ///
  /// # Errors
  ///
  /// Returns [`OrbitalError::Invalid`] when token grouping fails or any name is empty or longer
  /// than 100 bytes.
  pub fn new(emotes: Vec<Emote>, config: RolloutConfig) -> Result<Self, OrbitalError> {
    if emotes
      .iter()
      .any(|emote| emote.name.is_empty() || emote.name.len() > MAX_ITEM_NAME_LEN)
    {
      return Err(OrbitalError::Invalid);
    }
    let overlays: Vec<bool> = emotes.iter().map(|emote| emote.overlaying).collect();
    resolve_tokens(&overlays)?;
    let overlay_count = overlays.iter().filter(|flag| **flag).count();
    Ok(Self {
      emotes,
      config,
      overlay_count,
    })
  }

  /// Builds the strict JSON body, encoding each thumbnail as `sprite_png_b64`.
  ///
  /// # Errors
  ///
  /// Returns [`OrbitalError::Invalid`] when `thumbnails` does not have one entry per emote.
  pub fn request(
    &self,
    thumbnails: &[Option<Vec<u8>>],
  ) -> Result<OrbitalRolloutRequest, OrbitalError> {
    if thumbnails.len() != self.emotes.len() {
      return Err(OrbitalError::Invalid);
    }
    let items = self
      .emotes
      .iter()
      .zip(thumbnails)
      .map(|(emote, thumbnail)| OrbitalItemRequest {
        name: emote.name.clone(),
        overlay: emote.overlaying,
        sprite_png_b64: thumbnail.as_ref().map(|bytes| STANDARD.encode(bytes)),
      })
      .collect();
    Ok(OrbitalRolloutRequest {
      items,
      scenario: self.config.scenario,
      animate: self.config.mode.animate(),
      include_diagram: self.config.diagram.is_included(),
      size: self.config.size.get(),
    })
  }

  /// Verifies `response` against this plan and returns media bytes safe to upload.
  ///
  /// # Errors
  ///
  /// Returns [`OrbitalError::Invalid`] when physics verification fails or the telemetry diagram is
  /// missing or unexpected.
  pub fn resolve(self, response: OrbitalRolloutResponse) -> Result<VerifiedRollout, OrbitalError> {
    let media = verify_and_decode_media(self.config.scenario, Some(self.config.mode), &response)?;
    let diagram_png = match (self.config.diagram, response.diagram_png_b64.as_deref()) {
      (Diagram::Include, Some(encoded)) => Some(decode_diagram(encoded)?),
      (Diagram::Omit, None) => None,
      _ => return Err(OrbitalError::Invalid),
    };
    Ok(VerifiedRollout {
      emotes: self.emotes,
      scenario: self.config.scenario,
      size: self.config.size,
      overlay_count: self.overlay_count,
      min_separation: response.min_separation,
      max_energy_drift: response.max_energy_drift,
      final_ftle: response.final_ftle,
      sim_steps: response.sim_steps,
      media,
      media_mime: response.media_mime,
      diagram_png,
    })
  }
}

/// A rollout whose diagnostics and media matched the certified specification.
#[derive(Clone, Debug)]
pub struct VerifiedRollout {
  emotes: Vec<Emote>,
  scenario: Scenario,
  size: Size,
  overlay_count: usize,
  min_separation: f64,
  max_energy_drift: f64,
  final_ftle: f64,
  sim_steps: u32,
  media: Vec<u8>,
  media_mime: String,
  diagram_png: Option<Vec<u8>>,
}

impl VerifiedRollout {
  /// Catalog emotes in token order.
  #[must_use]
  pub fn emotes(&self) -> &[Emote] {
    &self.emotes
  }

  /// Scenario that was integrated.
  #[must_use]
  pub const fn scenario(&self) -> Scenario {
    self.scenario
  }

  /// Resolution tier used to render the output.
  #[must_use]
  pub const fn size(&self) -> Size {
    self.size
  }

  /// Decoded WebP or PNG bytes.
  #[must_use]
  pub fn media(&self) -> &[u8] {
    &self.media
  }

  /// `image/webp` or `image/png`.
  #[must_use]
  pub fn media_mime(&self) -> &str {
    &self.media_mime
  }

  /// Telemetry PNG, present only when requested.
  #[must_use]
  pub fn diagram_png(&self) -> Option<&[u8]> {
    self.diagram_png.as_deref()
  }
}

impl fmt::Display for VerifiedRollout {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let overlay_note = if self.overlay_count == 0 {
      String::new()
    } else if self.overlay_count == 1 {
      ", 1 overlay".into()
    } else {
      format!(", {} overlays", self.overlay_count)
    };
    write!(
      f,
      "Let **{}** evolve under LogH Yoshida-4{overlay_note} · `min r = {:.4}` · `max |ΔH| = {:.1e}` · `λ = {:.2}` · {} steps...",
      self.scenario.label(),
      self.min_separation,
      self.max_energy_drift,
      self.final_ftle,
      self.sim_steps
    )
  }
}

#[cfg(test)]
mod tests;
