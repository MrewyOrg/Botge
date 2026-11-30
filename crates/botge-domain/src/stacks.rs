//! Validates personal emote stack names, editor input, and replayable recipes.

use std::{fmt, num::NonZeroU64, str::FromStr};

use serde::{Deserialize, Serialize};

use crate::emotes::valid_seven_id;

/// Largest library one member can maintain in a single server.
pub const MAX_STACKS: usize = 50;
/// Maximum visible characters in a stack name.
pub const MAX_STACK_NAME: u16 = 40;
/// Maximum ordered inputs in one stack.
pub const MAX_STACK_LAYERS: usize = 16;
/// Maximum editor text length in Discord's UTF-16 code units.
pub const MAX_EDITOR_TEXT: u16 = 2000;

/// The server and member whose private library an operation may access.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StackScope {
  /// The server in which the stack is saved.
  pub guild: NonZeroU64,
  /// The member who owns the stack.
  pub owner: NonZeroU64,
}

/// A trimmed display name whose lookup key ignores ASCII case.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StackName(String);

impl StackName {
  /// Returns the display name with the member's capitalization.
  #[must_use]
  pub fn as_str(&self) -> &str {
    &self.0
  }

  /// Returns the normalized name used for lookup and sorting.
  #[must_use]
  pub fn key(&self) -> String {
    self.0.to_ascii_lowercase()
  }
}

impl FromStr for StackName {
  type Err = StackProblem;

  fn from_str(input: &str) -> Result<Self, Self::Err> {
    let name = input.trim();
    if name.is_empty()
      || name.len() > usize::from(MAX_STACK_NAME)
      || !name
        .bytes()
        .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b' ' | b'-' | b'_'))
    {
      return Err(StackProblem::Name);
    }
    Ok(Self(name.to_owned()))
  }
}

/// One emote reference from the editor before catalog resolution.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StackInput<'a> {
  /// An exact display name, matched without regard to ASCII case.
  Name(&'a str),
  /// An explicit 7TV ID that must be present in the current catalog.
  Id(&'a str),
}

/// Reads one catalog reference per nonempty line in display order.
///
/// The `7tv:` prefix is reserved for explicit provider IDs. Refer to a catalog name
/// beginning with that prefix by its provider ID.
///
/// # Errors
///
/// Returns a stack problem if the editor text is oversized, the layer count is invalid, or an
/// explicit ID is malformed. Each error position counts layers after ignoring blank lines.
pub fn stack_inputs(input: &str) -> Result<Vec<StackInput<'_>>, StackProblem> {
  if input.len() > usize::from(MAX_EDITOR_TEXT) * 3
    || input.encode_utf16().count() > usize::from(MAX_EDITOR_TEXT)
  {
    return Err(StackProblem::EditorText);
  }
  let mut inputs = Vec::with_capacity(MAX_STACK_LAYERS);
  for line in input.lines().map(str::trim).filter(|line| !line.is_empty()) {
    if inputs.len() == MAX_STACK_LAYERS {
      return Err(StackProblem::LayerCount);
    }
    let entry = if let Some(id) = line.strip_prefix("7tv:") {
      if !valid_seven_id(id) {
        return Err(StackProblem::InvalidId(inputs.len() + 1));
      }
      StackInput::Id(id)
    } else {
      StackInput::Name(line)
    };
    inputs.push(entry);
  }
  if inputs.is_empty() {
    return Err(StackProblem::LayerCount);
  }
  Ok(inputs)
}

/// Parses the requested provider scale and applies the editor default when it is blank.
///
/// # Errors
///
/// Returns a stack problem for values other than 1, 2, 3, and 4.
pub fn stack_scale(input: &str) -> Result<u16, StackProblem> {
  match input.trim() {
    "" | "2" => Ok(2),
    "1" => Ok(1),
    "3" => Ok(3),
    "4" => Ok(4),
    _ => Err(StackProblem::Scale),
  }
}

/// Determines how an overlay fits its base column.
#[derive(Clone, Copy, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum StackFit {
  /// Preserves the overlay's aspect ratio.
  #[default]
  Natural,
  /// Fits the overlay to the full column height.
  Stretch,
}

impl StackFit {
  /// Returns the value accepted by the editor.
  #[must_use]
  pub const fn as_str(self) -> &'static str {
    match self {
      Self::Natural => "natural",
      Self::Stretch => "stretch",
    }
  }
}

impl FromStr for StackFit {
  type Err = StackProblem;

  fn from_str(input: &str) -> Result<Self, Self::Err> {
    let fit = input.trim();
    if fit.is_empty() || fit.eq_ignore_ascii_case(Self::Natural.as_str()) {
      return Ok(Self::Natural);
    }
    if fit.eq_ignore_ascii_case(Self::Stretch.as_str()) {
      return Ok(Self::Stretch);
    }
    Err(StackProblem::Fit)
  }
}

/// The placement derived from the catalog when a stack is previewed.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Placement {
  /// Starts a new column.
  Base,
  /// Draws over the most recent base.
  Overlay,
}

/// One catalog emote and its placement in a previewed composition.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct StackLayer {
  /// The exact provider ID, independent of the catalog display name.
  pub id: String,
  /// The placement shown for this layer in the preview.
  pub placement: Placement,
}

/// A validated recipe that can be rendered again with fresh catalog media.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(try_from = "RecipeFields")]
pub struct StackRecipe {
  layers: Vec<StackLayer>,
  scale: u16,
  fit: StackFit,
}

#[derive(Deserialize)]
struct RecipeFields {
  layers: Vec<StackLayer>,
  scale: u16,
  fit: StackFit,
}

impl TryFrom<RecipeFields> for StackRecipe {
  type Error = StackProblem;

  fn try_from(fields: RecipeFields) -> Result<Self, Self::Error> {
    Self::new(fields.layers, fields.scale, fields.fit)
  }
}

impl StackRecipe {
  /// Validates resolved layers and the selected render options.
  ///
  /// # Errors
  ///
  /// Returns a stack problem for an empty or oversized recipe, leading overlay, invalid ID,
  /// or out-of-range provider scale.
  pub fn new(layers: Vec<StackLayer>, scale: u16, fit: StackFit) -> Result<Self, StackProblem> {
    if layers.is_empty() || layers.len() > MAX_STACK_LAYERS {
      return Err(StackProblem::LayerCount);
    }
    if layers
      .first()
      .is_some_and(|layer| layer.placement == Placement::Overlay)
    {
      return Err(StackProblem::LeadingOverlay);
    }
    for (index, layer) in layers.iter().enumerate() {
      if !valid_seven_id(&layer.id) {
        return Err(StackProblem::InvalidId(index + 1));
      }
    }
    if !(1..=4).contains(&scale) {
      return Err(StackProblem::Scale);
    }
    Ok(Self { layers, scale, fit })
  }

  /// Returns the provider IDs and their placement in display order.
  #[must_use]
  pub fn layers(&self) -> &[StackLayer] {
    &self.layers
  }

  /// Returns the selected provider variant scale.
  #[must_use]
  pub const fn scale(&self) -> u16 {
    self.scale
  }

  /// Returns the selected overlay fit.
  #[must_use]
  pub const fn fit(&self) -> StackFit {
    self.fit
  }
}

/// Selects one particular revision for an edit or deletion.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StackVersion {
  /// Display name when the stack was read.
  pub name: StackName,
  /// Revision assigned by the last successful write.
  pub revision: NonZeroU64,
}

/// One saved stack with its reusable recipe and version.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SavedStack {
  /// Version used for mutations from an existing view.
  pub version: StackVersion,
  /// Recipe used for posting or opening the editor.
  pub recipe: StackRecipe,
}

/// Expected failures safe to display to the member who requested a stack operation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StackProblem {
  /// Empty, oversized, or unsupported stack name.
  Name,
  /// Editor text exceeds the allowed size.
  EditorText,
  /// The recipe has no layers or exceeds the layer limit.
  LayerCount,
  /// The numbered layer has a malformed provider ID.
  InvalidId(usize),
  /// The numbered layer is absent from the enabled catalog.
  Unavailable(usize),
  /// The first catalog emote is an overlay.
  LeadingOverlay,
  /// The provider scale is outside the supported range.
  Scale,
  /// The overlay fit is not recognized.
  Fit,
  /// The member already uses the normalized name in this server.
  DuplicateName,
  /// The member reached the per-server library capacity.
  Full,
  /// The requested stack does not exist in this library.
  Missing,
  /// The selected revision or control has expired or changed.
  Stale,
  /// The pending stack controls have reached capacity.
  Busy,
}

impl fmt::Display for StackProblem {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::Name => write!(
        f,
        "Enter a stack name of 1 to {MAX_STACK_NAME} characters using letters, numbers, spaces, hyphens, or underscores."
      ),
      Self::EditorText => write!(
        f,
        "Use up to {MAX_EDITOR_TEXT} characters for the emote list."
      ),
      Self::LayerCount => write!(f, "Enter 1 to {MAX_STACK_LAYERS} emotes, one per line."),
      Self::InvalidId(index) => write!(f, "Layer {index} has an invalid 7TV ID."),
      Self::Unavailable(index) => write!(
        f,
        "Layer {index} is unavailable in this server's emote catalog."
      ),
      Self::LeadingOverlay => f.write_str("The first emote is an overlay. Put a base emote first."),
      Self::Scale => f.write_str("Choose a provider scale from 1 to 4."),
      Self::Fit => f.write_str("Choose natural or stretch for the overlay fit."),
      Self::DuplicateName => f.write_str("You already have a stack with that name in this server."),
      Self::Full => write!(f, "You can save up to {MAX_STACKS} stacks in this server."),
      Self::Missing => f.write_str("You do not have that saved stack in this server."),
      Self::Stale => f.write_str("This stack control is out of date. Reopen /emote-stack."),
      Self::Busy => f.write_str("Too many stack controls are open. Try again shortly."),
    }
  }
}

impl std::error::Error for StackProblem {}

#[cfg(test)]
mod tests;
