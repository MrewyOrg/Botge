//! Builds the private stack editor, preview, browser, and confirmation messages.

use botge_app::{
  Composition,
  stacks::{StackDeletion, StackEditor, StackFields, StackPage, StackPreview},
};
use botge_domain::stacks::{MAX_EDITOR_TEXT, MAX_STACK_NAME};
use serenity::{
  all::{ActionRow, ActionRowComponent, ButtonStyle, InputTextStyle},
  builder::{
    CreateActionRow, CreateAllowedMentions, CreateAttachment, CreateButton, CreateInputText,
    CreateInteractionResponse, CreateInteractionResponseMessage, CreateModal,
    EditInteractionResponse,
  },
};

use super::{Action, BUTTON_PREFIX, FORM_PREFIX, edit_text};
use crate::commands::persona;

const FIELD_NAME: &str = "stack-name";
const FIELD_LAYERS: &str = "stack-emotes";
const FIELD_SCALE: &str = "stack-scale";
const FIELD_FIT: &str = "stack-fit";

/// Presents the four fields supported by the existing Discord modal builder.
pub(super) fn editor(editor: StackEditor) -> CreateInteractionResponse {
  let StackEditor { token, fields } = editor;
  let inputs = [
    CreateInputText::new(InputTextStyle::Short, "Stack name", FIELD_NAME)
      .max_length(MAX_STACK_NAME)
      .required(true),
    CreateInputText::new(
      InputTextStyle::Paragraph,
      "Emotes, one per line",
      FIELD_LAYERS,
    )
    .max_length(MAX_EDITOR_TEXT)
    .required(true)
    .placeholder("Enter emote names or 7tv:<id>. I'll place overlays automatically."),
    CreateInputText::new(InputTextStyle::Short, "Provider scale (1–4)", FIELD_SCALE)
      .max_length(1)
      .required(false)
      .placeholder("2"),
    CreateInputText::new(
      InputTextStyle::Short,
      "Overlay fit (natural or stretch)",
      FIELD_FIT,
    )
    .max_length(7)
    .required(false)
    .placeholder("natural"),
  ];
  let values = [fields.name, fields.layers, fields.scale, fields.fit];
  let rows = inputs
    .into_iter()
    .zip(values)
    .map(|(input, value)| {
      let input = if value.is_empty() {
        input
      } else {
        input.value(value)
      };
      CreateActionRow::InputText(input)
    })
    .collect();
  CreateInteractionResponse::Modal(
    CreateModal::new(format!("{FORM_PREFIX}{token}"), "Emote stack").components(rows),
  )
}

/// Extracts the declared editor fields from Discord's typed modal data.
pub(super) fn submitted_fields(rows: &[ActionRow]) -> StackFields {
  let value = |id: &str| {
    rows
      .iter()
      .flat_map(|row| &row.components)
      .find_map(|component| match component {
        ActionRowComponent::InputText(input) if input.custom_id == id => input.value.clone(),
        _ => None,
      })
      .unwrap_or_default()
  };
  StackFields {
    name: value(FIELD_NAME),
    layers: value(FIELD_LAYERS),
    scale: value(FIELD_SCALE),
    fit: value(FIELD_FIT),
  }
}

/// Creates the edited private preview with the controls applicable to its outcome.
pub(super) fn preview(preview: StackPreview) -> EditInteractionResponse {
  let StackPreview { output, token } = preview;
  match output {
    Composition::Image(image) => edit_text(persona::calm(
      "Preview ready... save this layout or edit the draft.",
    ))
    .new_attachment(CreateAttachment::bytes(image.bytes, image.filename))
    .components(draft_controls(&token, true)),
    Composition::Text(reason) => {
      edit_text(persona::soft(reason)).components(draft_controls(&token, false))
    }
  }
}

/// Shows Save only when the preview has a rendered recipe ready to commit.
pub(super) fn draft_controls(token: &str, ready: bool) -> Vec<CreateActionRow> {
  let mut buttons = Vec::with_capacity(2);
  if ready {
    buttons.push(button(token, Action::Save, "Save", ButtonStyle::Success));
  }
  buttons.push(button(
    token,
    Action::EditDraft,
    "Edit draft",
    ButtonStyle::Secondary,
  ));
  vec![CreateActionRow::Buttons(buttons)]
}

/// Shows the current stack's details and page controls.
pub(super) fn page(current: Option<StackPage>) -> CreateInteractionResponseMessage {
  let Some(StackPage { page, token }) = current else {
    return message(persona::soft(
      "You don't have any saved emote stacks here yet... use `/emote-stack new` to create one.",
    ))
    .components(Vec::new());
  };
  let recipe = &page.item.recipe;
  let position = page.index + 1;
  message(format!(
    "`{}`\n{} emote(s) · Scale {} · {} fit\nStack {position} of {}",
    page.item.version.name.as_str(),
    recipe.layers().len(),
    recipe.scale(),
    recipe.fit().as_str(),
    page.total
  ))
  .components(vec![CreateActionRow::Buttons(vec![
    button(&token, Action::Previous, "Previous", ButtonStyle::Secondary).disabled(page.index == 0),
    button(&token, Action::Next, "Next", ButtonStyle::Secondary).disabled(position >= page.total),
    button(&token, Action::Refresh, "Refresh", ButtonStyle::Secondary),
    button(&token, Action::Edit, "Edit", ButtonStyle::Primary),
    button(&token, Action::Delete, "Delete", ButtonStyle::Danger),
  ])])
}

/// Confirms the specific stack the member chose to delete.
pub(super) fn deletion(prompt: &StackDeletion) -> CreateInteractionResponseMessage {
  message(format!(
    "Delete your saved emote stack `{}`?",
    prompt.name.as_str()
  ))
  .components(vec![CreateActionRow::Buttons(vec![
    button(
      &prompt.token,
      Action::Confirm,
      "Delete stack",
      ButtonStyle::Danger,
    ),
    button(
      &prompt.token,
      Action::Cancel,
      "Cancel",
      ButtonStyle::Secondary,
    ),
  ])])
}

/// Creates an interaction message with Discord mentions disabled.
pub(super) fn message(content: impl Into<String>) -> CreateInteractionResponseMessage {
  CreateInteractionResponseMessage::new()
    .allowed_mentions(CreateAllowedMentions::new())
    .content(content)
}

/// Serializes a button's token and distinct action into Discord's custom ID.
fn button(token: &str, action: Action, label: &str, style: ButtonStyle) -> CreateButton {
  CreateButton::new(format!("{BUTTON_PREFIX}{token}:{}", action.key()))
    .label(label)
    .style(style)
}
