//! Checks the editor grammar and the invariants shared by live and persisted recipes.

use super::*;

const ID: &str = "0123456789abcdef01234567";

fn layer(placement: Placement) -> StackLayer {
  StackLayer {
    id: ID.to_owned(),
    placement,
  }
}

/// Checks ordered editor references, blank lines, and the input cap.
///
/// # Errors
///
/// Returns an unexpected fixture or operation error.
///
/// # Panics
///
/// Panics if an observed outcome differs from the expected behavior.
#[test]
fn editor_accepts_only_emote_references_in_order() -> anyhow::Result<()> {
  let text = format!("  Cat Wave \r\n\r\n7tv:{ID}\n Cat Wave \n");
  assert_eq!(
    stack_inputs(&text)?,
    [
      StackInput::Name("Cat Wave"),
      StackInput::Id(ID),
      StackInput::Name("Cat Wave")
    ]
  );
  assert_eq!(stack_inputs("\n  "), Err(StackProblem::LayerCount));
  assert_eq!(
    stack_inputs("Cat\n\n7tv:bad"),
    Err(StackProblem::InvalidId(2))
  );
  assert_eq!(stack_inputs("+ Cat")?, [StackInput::Name("+ Cat")]);
  assert_eq!(
    stack_inputs(&"Cat\n".repeat(MAX_STACK_LAYERS))?.len(),
    MAX_STACK_LAYERS
  );
  assert_eq!(
    stack_inputs(&"Cat\n".repeat(MAX_STACK_LAYERS + 1)),
    Err(StackProblem::LayerCount)
  );
  assert_eq!(
    stack_inputs(&"💡".repeat(1001)),
    Err(StackProblem::EditorText)
  );
  Ok(())
}

/// Checks display names and the supported scale and fit values.
///
/// # Errors
///
/// Returns an unexpected fixture or operation error.
///
/// # Panics
///
/// Panics if an observed outcome differs from the expected behavior.
#[test]
fn validates_names_and_editor_options() -> anyhow::Result<()> {
  let name = "  Cat-Team_ 2 ".parse::<StackName>()?;
  assert_eq!(name.as_str(), "Cat-Team_ 2");
  assert_eq!(name.key(), "cat-team_ 2");
  for bad in ["", "space\there", "Cat✨", "Cat/Wave"] {
    assert_eq!(bad.parse::<StackName>(), Err(StackProblem::Name));
  }
  assert_eq!("a".repeat(40).parse::<StackName>()?.as_str().len(), 40);
  assert_eq!("a".repeat(41).parse::<StackName>(), Err(StackProblem::Name));
  assert_eq!(stack_scale(" "), Ok(2));
  assert_eq!(stack_scale("4"), Ok(4));
  assert_eq!(stack_scale("0"), Err(StackProblem::Scale));
  assert_eq!(" STRETCH ".parse::<StackFit>(), Ok(StackFit::Stretch));
  assert_eq!("".parse::<StackFit>(), Ok(StackFit::Natural));
  assert_eq!("wide".parse::<StackFit>(), Err(StackProblem::Fit));
  Ok(())
}

/// Checks round trips and rejects bad recipe data using the storage format.
///
/// # Errors
///
/// Returns an unexpected fixture or operation error.
///
/// # Panics
///
/// Panics if an observed outcome differs from the expected behavior.
#[test]
fn persisted_recipes_recheck_live_invariants() -> anyhow::Result<()> {
  let recipe = StackRecipe::new(
    vec![
      layer(Placement::Base),
      layer(Placement::Overlay),
      layer(Placement::Base),
    ],
    4,
    StackFit::Stretch,
  )?;
  let data = serde_json::to_string(&recipe)?;
  assert_eq!(serde_json::from_str::<StackRecipe>(&data)?, recipe);
  for (id, placement, scale) in [(ID, "overlay", 2), ("outside", "base", 2), (ID, "base", 5)] {
    let json = serde_json::json!({
      "layers": [{"id": id, "placement": placement}], "scale": scale, "fit": "natural"
    });
    assert!(serde_json::from_value::<StackRecipe>(json).err().is_some());
  }
  let too_many = vec![layer(Placement::Base); MAX_STACK_LAYERS + 1];
  assert_eq!(
    StackRecipe::new(too_many, 2, StackFit::Natural),
    Err(StackProblem::LayerCount)
  );
  Ok(())
}
