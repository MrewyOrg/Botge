//! Compose-rollout planning and the Discord caption for a verified reply.

use core::fmt;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use botge_domain::emotes::Emote;

use crate::{
  Diagram, LayoutError, PlannedSlot, RenderMode, RoboticsError, Size,
  physics::verify_and_decode_media,
  plan_layout,
  types::{ComposeItemRequest, ComposeRolloutRequest, ComposeRolloutResponse, decode_diagram},
};

/// Maximum emote name length accepted by the robotics sidecar.
const MAX_ITEM_NAME_LEN: usize = 100;

/// Output options for one `/robot-emote` rollout.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RolloutConfig {
  /// Provider image scale used when the command fetched thumbnails.
  pub size: Size,
  /// Animated WebP or still PNG strip.
  pub mode: RenderMode,
  /// Whether the telemetry PNG was requested.
  pub diagram: Diagram,
}

/// Plans one compose rollout and checks the sidecar response before anything is shown.
#[derive(Clone, Debug)]
pub struct RolloutPlan {
  emotes: Vec<Emote>,
  config: RolloutConfig,
  num_columns: u8,
  slots: Vec<PlannedSlot>,
}

impl RolloutPlan {
  /// Builds a plan from catalog emotes in compose order.
  ///
  /// # Errors
  ///
  /// Returns [`RoboticsError::Invalid`] when the emote count is outside `1..=4` or a name is
  /// empty or longer than 100 bytes.
  pub fn new(emotes: Vec<Emote>, config: RolloutConfig) -> Result<Self, RoboticsError> {
    if emotes
      .iter()
      .any(|emote| emote.name.is_empty() || emote.name.len() > MAX_ITEM_NAME_LEN)
    {
      return Err(RoboticsError::Invalid);
    }
    let overlays: Vec<bool> = emotes.iter().map(|emote| emote.overlaying).collect();
    let (num_columns, slots) =
      plan_layout(&overlays).map_err(|_error: LayoutError| RoboticsError::Invalid)?;
    Ok(Self {
      emotes,
      config,
      num_columns,
      slots,
    })
  }

  /// Builds the strict JSON body, encoding each thumbnail as `sprite_png_b64`.
  ///
  /// # Errors
  ///
  /// Returns [`RoboticsError::Invalid`] when `thumbnails` does not have one entry per emote.
  pub fn request(
    &self,
    thumbnails: &[Option<Vec<u8>>],
  ) -> Result<ComposeRolloutRequest, RoboticsError> {
    if thumbnails.len() != self.emotes.len() {
      return Err(RoboticsError::Invalid);
    }
    let items = self
      .emotes
      .iter()
      .zip(thumbnails)
      .map(|(emote, thumbnail)| ComposeItemRequest {
        name: emote.name.clone(),
        overlay: emote.overlaying,
        sprite_png_b64: thumbnail.as_ref().map(|bytes| STANDARD.encode(bytes)),
      })
      .collect();
    Ok(ComposeRolloutRequest {
      items,
      animate: self.config.mode.animate(),
      include_diagram: self.config.diagram.is_included(),
      size: self.config.size.get(),
    })
  }

  /// Checks `response` against this plan and returns the bytes safe to send.
  ///
  /// # Errors
  ///
  /// Returns [`RoboticsError::Invalid`] when physics verification fails or the diagram is missing
  /// or unexpected.
  pub fn resolve(self, response: ComposeRolloutResponse) -> Result<VerifiedRollout, RoboticsError> {
    let media = verify_and_decode_media(
      self.num_columns,
      &self.slots,
      Some(self.config.mode),
      &response,
    )?;
    let diagram_png = match (self.config.diagram, response.diagram_png_b64.as_deref()) {
      (Diagram::Include, Some(encoded)) => Some(decode_diagram(encoded)?),
      (Diagram::Omit, None) => None,
      _ => return Err(RoboticsError::Invalid),
    };
    let overlay_count = self.slots.iter().filter(|slot| slot.overlay).count();
    let settled = response.slots.iter().all(|slot| slot.settled);
    Ok(VerifiedRollout {
      emotes: self.emotes,
      size: self.config.size,
      num_columns: self.num_columns,
      overlay_count,
      clearance_m: response.min_rim_clearance_m,
      settled,
      media,
      media_mime: response.media_mime,
      diagram_png,
    })
  }
}

/// A rollout whose media and slot map matched the certificate.
#[derive(Clone, Debug)]
pub struct VerifiedRollout {
  emotes: Vec<Emote>,
  size: Size,
  num_columns: u8,
  overlay_count: usize,
  clearance_m: f64,
  settled: bool,
  media: Vec<u8>,
  media_mime: String,
  diagram_png: Option<Vec<u8>>,
}

impl VerifiedRollout {
  /// Catalog emotes in compose order.
  #[must_use]
  pub fn emotes(&self) -> &[Emote] {
    &self.emotes
  }

  /// Provider scale used to fetch the thumbnails.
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

  /// Telemetry PNG, present only when the plan requested it.
  #[must_use]
  pub fn diagram_png(&self) -> Option<&[u8]> {
    self.diagram_png.as_deref()
  }
}

impl fmt::Display for VerifiedRollout {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let columns = count_label(usize::from(self.num_columns), "col", "cols");
    let overlays = count_label(self.overlay_count, "overlay", "overlays");
    let state = if self.settled { "settled" } else { "unsettled" };
    write!(
      f,
      "Built 3D `/emote-compose` ({columns}, {overlays}) · clear {:.2} m · {state}",
      self.clearance_m
    )
  }
}

fn count_label(count: usize, one: &str, many: &str) -> String {
  let word = if count == 1 { one } else { many };
  format!("{count} {word}")
}

#[cfg(test)]
mod tests;
