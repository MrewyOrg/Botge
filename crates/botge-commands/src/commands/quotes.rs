//! Maps personal quote commands and controls to Discord responses without sending mentions.

use std::{num::NonZeroU64, time::Duration};

use anyhow::Result;
use botge_app::{
  paging::PageMove,
  quotes::{QuoteChange, QuoteForm, QuoteFormKind, QuoteMessageAction, QuotePage, QuotePageAction},
};
use botge_domain::quotes::{MAX_QUOTE_NAME, QuoteProblem};
use serenity::{
  all::{
    ActionRowComponent, ButtonStyle, CommandInteraction, CommandOptionType, CommandType,
    ComponentInteraction, InputTextStyle, InteractionContext, ModalInteraction, ResolvedTarget,
  },
  builder::{
    CreateActionRow, CreateAllowedMentions, CreateButton, CreateCommand, CreateCommandOption,
    CreateEmbed, CreateEmbedFooter, CreateInputText, CreateInteractionResponse,
    CreateInteractionResponseMessage, CreateModal, EditInteractionResponse,
  },
  http::Http,
};

use super::{Commands, persona, string};

pub(super) const POST: &str = "quote";
pub(super) const LIST: &str = "quote-list";
pub(super) const SAVE: &str = "Save Quote";
pub(super) const DELETE: &str = "Delete Saved Quote";

const BUTTON_PREFIX: &str = "quotes:page:";
const FORM_PREFIX: &str = "quotes:form:";
const FIELD: &str = "quote-input";
/// Leave time to deliver the initial response within Discord's three-second window.
const LOOKUP_WAIT: Duration = Duration::from_secs(2);

/// Registers quote retrieval, private browsing, and both message context actions.
pub(super) fn definitions() -> [(&'static str, CreateCommand); 4] {
  let command = |name| {
    CreateCommand::new(name).contexts(vec![
      InteractionContext::Guild,
      InteractionContext::PrivateChannel,
      InteractionContext::BotDm,
    ])
  };
  [
    (
      POST,
      command(POST)
        .description("Post one of your saved quotes")
        .add_option(
          CreateCommandOption::new(
            CommandOptionType::String,
            "name",
            "Name of your saved quote",
          )
          .required(true)
          .max_length(MAX_QUOTE_NAME)
          .set_autocomplete(true),
        ),
    ),
    (
      LIST,
      command(LIST).description("Browse and manage your saved quotes"),
    ),
    (SAVE, command(SAVE).kind(CommandType::Message)),
    (DELETE, command(DELETE).kind(CommandType::Message)),
  ]
}

impl Commands {
  /// Dispatches quote slash and message context commands.
  ///
  /// # Errors
  ///
  /// Returns an error if the Discord response fails.
  pub(super) async fn quote_command(
    &self,
    http: &Http,
    command: &CommandInteraction,
  ) -> Result<()> {
    let user = command.user.id.into();
    let result = match command.data.name.as_str() {
      POST => {
        let name = string(&command.data.options, "name").unwrap_or_default();
        within_lookup(self.application.personal_quote(user, name))
          .await
          .map(|quote| CreateInteractionResponse::Message(message(quote.text.into_string())))
      }
      LIST => within_lookup(self.application.open_quote_page(user))
        .await
        .map(|page| CreateInteractionResponse::Message(page_message(page).ephemeral(true))),
      name => {
        let text = match command.data.target() {
          Some(ResolvedTarget::Message(message)) => message.content.as_str(),
          _ => "",
        };
        let action = if name == SAVE {
          QuoteMessageAction::Save
        } else {
          QuoteMessageAction::Delete
        };
        within_lookup(self.application.quote_message_form(user, text, action))
          .await
          .map(form_response)
      }
    };
    command.create_response(http, response(result)).await?;
    Ok(())
  }

  /// Updates a quote page or opens a mutation form after verifying its owner.
  ///
  /// # Errors
  ///
  /// Returns an error if the Discord response fails.
  pub(super) async fn quote_button(&self, http: &Http, button: ComponentInteraction) -> Result<()> {
    let Some(control) = button.data.custom_id.strip_prefix(BUTTON_PREFIX) else {
      return Ok(());
    };
    let user = button.user.id.into();
    let result = self.use_quote_button(user, control).await;
    button.create_response(http, response(result)).await?;
    Ok(())
  }

  /// Uses a page action without taking a name or quote text from a Discord control ID.
  ///
  /// # Errors
  ///
  /// Returns an error if the control or lookup cannot be used.
  async fn use_quote_button(
    &self,
    user: NonZeroU64,
    control: &str,
  ) -> Result<CreateInteractionResponse> {
    let (token, action) = control.split_once(':').ok_or(QuoteProblem::Stale)?;
    let movement = match action {
      "previous" => PageMove::Previous,
      "refresh" => PageMove::Refresh,
      "next" => PageMove::Next,
      "rename" => {
        return self
          .application
          .quote_page_form(user, token, QuotePageAction::Rename)
          .map(form_response);
      }
      "delete" => {
        return self
          .application
          .quote_page_form(user, token, QuotePageAction::Delete)
          .map(form_response);
      }
      "retry" => {
        return self
          .application
          .reopen_quote_form(user, token)
          .map(form_response);
      }
      _ => return Err(QuoteProblem::Stale.into()),
    };
    let page = within_lookup(self.application.move_quote_page(user, token, movement)).await?;
    Ok(CreateInteractionResponse::UpdateMessage(page_message(page)))
  }

  /// Defers privately before applying a quote form's one-use grant.
  ///
  /// # Errors
  ///
  /// Returns an error if the deferred response or subsequent edit fails.
  pub(super) async fn quote_modal(
    &self,
    http: &Http,
    modal: &ModalInteraction,
    token: &str,
  ) -> Result<()> {
    let user = modal.user.id.into();
    modal.defer_ephemeral(http).await?;
    let result = self
      .application
      .submit_quote_form(user, token, form_input(modal))
      .await;
    let mut reply = EditInteractionResponse::new().allowed_mentions(CreateAllowedMentions::new());
    let text = match result {
      Ok(QuoteChange::Saved(name)) => {
        persona::calm(format!("Saved your quote “{}”...", name.as_str()))
      }
      Ok(QuoteChange::Renamed(name)) => persona::calm(format!(
        "Renamed it to “{}”... refresh to update the list.",
        name.as_str()
      )),
      Ok(QuoteChange::Deleted) => persona::calm("Deleted your saved quote..."),
      Err(error) => {
        if retryable(&error) {
          // The form is still unspent, so the same token reopens it.
          reply = reply.components(vec![CreateActionRow::Buttons(vec![
            CreateButton::new(format!("{BUTTON_PREFIX}{token}:retry"))
              .label("Try again")
              .style(ButtonStyle::Primary),
          ])]);
        }
        persona::soft(failure(&error))
      }
    };
    modal.edit_response(http, reply.content(text)).await?;
    Ok(())
  }
}

/// Returns the token only for quote forms, leaving other modal handlers untouched.
pub(super) fn form_token(custom_id: &str) -> Option<&str> {
  custom_id.strip_prefix(FORM_PREFIX)
}

/// Applies Discord's acknowledgement budget to lookups that precede the initial response.
///
/// # Errors
///
/// Returns the lookup error or the elapsed deadline.
async fn within_lookup<T>(lookup: impl Future<Output = Result<T>>) -> Result<T> {
  tokio::time::timeout(LOOKUP_WAIT, lookup).await?
}

/// Reads only the text input installed by the quote form.
fn form_input(modal: &ModalInteraction) -> &str {
  modal
    .data
    .components
    .iter()
    .flat_map(|row| &row.components)
    .find_map(|component| match component {
      ActionRowComponent::InputText(input) if input.custom_id == FIELD => input.value.as_deref(),
      _ => None,
    })
    .unwrap_or_default()
}

/// Wraps a user-facing response or translates a private quote failure.
fn response(result: Result<CreateInteractionResponse>) -> CreateInteractionResponse {
  result.unwrap_or_else(|error| {
    CreateInteractionResponse::Message(message(persona::soft(failure(&error))).ephemeral(true))
  })
}

/// Whether new input can fix the failure, which leaves the submitted form usable.
fn retryable(error: &anyhow::Error) -> bool {
  matches!(
    error.downcast_ref::<QuoteProblem>(),
    Some(QuoteProblem::Name | QuoteProblem::DuplicateName | QuoteProblem::Confirmation)
  )
}

/// Displays a known quote error and keeps system diagnostics in the process log.
fn failure(error: &anyhow::Error) -> String {
  if let Some(problem) = error.downcast_ref::<QuoteProblem>() {
    return problem.to_string();
  }
  tracing::warn!(%error, message = "personal quote operation failed");
  "That quote operation didn't go through... try again in a moment.".to_owned()
}

/// Builds a message with an empty allowed-mentions policy.
fn message(text: impl Into<String>) -> CreateInteractionResponseMessage {
  CreateInteractionResponseMessage::new()
    .content(text)
    .allowed_mentions(CreateAllowedMentions::new())
}

/// Presents a single quote with navigation and mutation actions.
fn page_message(result: Option<QuotePage>) -> CreateInteractionResponseMessage {
  let Some(QuotePage { page, token }) = result else {
    return message(persona::soft(
      "You don't have any saved quotes yet... use Apps → Save Quote on a message.",
    ))
    .embeds(Vec::new())
    .components(Vec::new());
  };
  let button = |action, label, style| {
    CreateButton::new(format!("{BUTTON_PREFIX}{token}:{action}"))
      .label(label)
      .style(style)
  };
  CreateInteractionResponseMessage::new()
    .allowed_mentions(CreateAllowedMentions::new())
    .content("")
    .embed(
      CreateEmbed::new()
        .title(page.item.version.name.as_str())
        .description(page.item.text.into_string())
        .footer(CreateEmbedFooter::new(format!(
          "Quote {} of {}",
          page.index + 1,
          page.total
        ))),
    )
    .components(vec![CreateActionRow::Buttons(vec![
      button("previous", "Previous", ButtonStyle::Secondary).disabled(page.index == 0),
      button("refresh", "Refresh", ButtonStyle::Secondary),
      button("next", "Next", ButtonStyle::Secondary).disabled(page.index + 1 == page.total),
      button("rename", "Rename", ButtonStyle::Secondary),
      button("delete", "Delete", ButtonStyle::Danger),
    ])])
}

/// Builds the name or deletion-confirmation form for the issued token.
fn form_response(form: QuoteForm) -> CreateInteractionResponse {
  let name_field =
    || CreateInputText::new(InputTextStyle::Short, "Quote name", FIELD).max_length(MAX_QUOTE_NAME);
  let (title, input) = match form.kind {
    QuoteFormKind::Save => ("Save Quote".to_owned(), name_field()),
    QuoteFormKind::Rename(name) => ("Rename Quote".to_owned(), name_field().value(name.as_str())),
    QuoteFormKind::Delete(name) => (
      format!("Delete {}", name.as_str()),
      CreateInputText::new(InputTextStyle::Short, "Type DELETE to confirm", FIELD).max_length(6),
    ),
  };
  CreateInteractionResponse::Modal(
    CreateModal::new(format!("{FORM_PREFIX}{}", form.token), title)
      .components(vec![CreateActionRow::InputText(input.required(true))]),
  )
}

#[cfg(test)]
mod tests;
