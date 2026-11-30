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

/// Checks every problem message, every scale, and each rejected recipe shape.
///
/// # Errors
///
/// Returns an unexpected fixture or operation error.
///
/// # Panics
///
/// Panics if an observed outcome differs from the expected behavior.
#[test]
fn reports_each_problem_and_recipe_rejection() -> anyhow::Result<()> {
  for (scale, expected) in [("1", 1), ("2", 2), ("3", 3), ("4", 4)] {
    assert_eq!(stack_scale(scale)?, expected);
  }
  assert_eq!(" Natural ".parse::<StackFit>(), Ok(StackFit::Natural));
  assert_eq!(StackFit::Natural.as_str(), "natural");
  let problems = [
    StackProblem::Name,
    StackProblem::EditorText,
    StackProblem::LayerCount,
    StackProblem::InvalidId(3),
    StackProblem::Unavailable(2),
    StackProblem::LeadingOverlay,
    StackProblem::Scale,
    StackProblem::Fit,
    StackProblem::DuplicateName,
    StackProblem::Full,
    StackProblem::Missing,
    StackProblem::Stale,
    StackProblem::Busy,
  ];
  let messages: std::collections::BTreeSet<_> = problems.iter().map(ToString::to_string).collect();
  assert_eq!(messages.len(), problems.len());
  assert!(messages.iter().all(|message| message.ends_with('.')));
  assert_eq!(
    StackRecipe::new(Vec::new(), 2, StackFit::Natural),
    Err(StackProblem::LayerCount)
  );
  assert_eq!(
    StackRecipe::new(vec![layer(Placement::Overlay)], 2, StackFit::Natural),
    Err(StackProblem::LeadingOverlay)
  );
  let invalid = StackLayer {
    id: "bad".to_owned(),
    placement: Placement::Overlay,
  };
  assert_eq!(
    StackRecipe::new(vec![layer(Placement::Base), invalid], 2, StackFit::Natural),
    Err(StackProblem::InvalidId(2))
  );
  for scale in [0, 5] {
    assert_eq!(
      StackRecipe::new(vec![layer(Placement::Base)], scale, StackFit::Natural),
      Err(StackProblem::Scale)
    );
  }
  let recipe = StackRecipe::new(vec![layer(Placement::Base)], 3, StackFit::Stretch)?;
  assert_eq!(
    (recipe.scale(), recipe.fit(), recipe.layers().len()),
    (3, StackFit::Stretch, 1)
  );
  Ok(())
}
