//! Adapts Discord commands, modals, and buttons to the private emote stack library.

use std::time::Duration;

use anyhow::Result;
use botge_app::{paging::PageMove, stacks::StackSave};
use botge_domain::stacks::{MAX_STACK_NAME, StackProblem, StackScope};
use serenity::{
  all::{
    CommandDataOption, CommandDataOptionValue, CommandInteraction, CommandOptionType,
    ComponentInteraction, GuildId, InstallationContext, InteractionContext, Member,
    ModalInteraction, Permissions,
  },
  builder::{
    CreateAllowedMentions, CreateAutocompleteResponse, CreateCommand, CreateCommandOption,
    CreateInteractionResponse, CreateInteractionResponseFollowup, EditInteractionResponse,
  },
  http::Http,
};

use super::{Commands, string};

mod post;
mod views;

/// Guild-only slash command for browsing, creating, and posting saved stacks.
pub(super) const NAME: &str = "emote-stack";
const NEW: &str = "new";
const LIST: &str = "list";
const POST: &str = "post";
const NAME_OPTION: &str = "name";
const FORM_PREFIX: &str = "stacks:form:";
const BUTTON_PREFIX: &str = "stacks:button:";
/// Leaves time for Discord's interaction callback after a local read.
const LOOKUP_WAIT: Duration = Duration::from_secs(2);
const MEMBERS_ONLY: &str = "Saved emote stacks are available to server members.";

/// Defines the guild-install command and its three subcommands.
pub(super) fn definition() -> CreateCommand {
  let subcommand =
    |name, description| CreateCommandOption::new(CommandOptionType::SubCommand, name, description);
  CreateCommand::new(NAME)
    .description("Build and reuse private 7TV emote stacks in this server")
    .contexts(vec![InteractionContext::Guild])
    .integration_types(vec![InstallationContext::Guild])
    .add_option(subcommand(NEW, "Preview and save a new stack"))
    .add_option(subcommand(LIST, "Browse and edit your saved stacks"))
    .add_option(
      subcommand(POST, "Post one of your saved stacks here").add_sub_option(
        CreateCommandOption::new(
          CommandOptionType::String,
          NAME_OPTION,
          "Name of your saved stack",
        )
        .required(true)
        .max_length(MAX_STACK_NAME)
        .set_autocomplete(true),
      ),
    )
}

/// Identifies this feature's modal and borrows its opaque token.
pub(super) fn form_token(custom_id: &str) -> Option<&str> {
  custom_id.strip_prefix(FORM_PREFIX)
}

/// Identifies this feature's buttons without consuming unidentified interactions.
pub(super) fn button_control(custom_id: &str) -> Option<&str> {
  custom_id.strip_prefix(BUTTON_PREFIX)
}

#[derive(Clone, Copy, Debug)]
enum Action {
  Previous,
  Next,
  Refresh,
  Edit,
  Delete,
  EditDraft,
  Save,
  Confirm,
  Cancel,
}

impl Action {
  /// Returns the serialized action in a button ID.
  const fn key(self) -> &'static str {
    match self {
      Self::Previous => "previous",
      Self::Next => "next",
      Self::Refresh => "refresh",
      Self::Edit => "edit",
      Self::Delete => "delete",
      Self::EditDraft => "edit-draft",
      Self::Save => "save",
      Self::Confirm => "confirm",
      Self::Cancel => "cancel",
    }
  }

  /// Parses a button control into its action and unchanged opaque token.
  fn parse(control: &str) -> Option<(Self, &str)> {
    let (token, key) = control.split_once(':')?;
    [
      Self::Previous,
      Self::Next,
      Self::Refresh,
      Self::Edit,
      Self::Delete,
      Self::EditDraft,
      Self::Save,
      Self::Confirm,
      Self::Cancel,
    ]
    .into_iter()
    .find(|action| action.key() == key)
    .map(|action| (action, token))
  }
}

impl Commands {
  /// Dispatches the stack subcommand after establishing its server-member scope.
  ///
  /// # Errors
  ///
  /// Returns an error if Discord rejects the response or acknowledgement.
  pub(super) async fn respond_stack(
    &self,
    http: &Http,
    command: &CommandInteraction,
  ) -> Result<()> {
    let response = match scope(command.guild_id, command.member.as_deref()) {
      Some(scope) => match subcommand(&command.data.options) {
        Some((NEW, _)) => self.application.open_stack_editor(scope).map(views::editor),
        Some((LIST, _)) => within_lookup(self.application.open_stack_page(scope))
          .await
          .map(|page| private(views::page(page))),
        Some((POST, options)) => {
          let Some(name) = string(options, NAME_OPTION) else {
            command
              .create_response(http, private_text(StackProblem::Name.to_string()))
              .await?;
            return Ok(());
          };
          return self.post_stack(http, command, scope, name).await;
        }
        _ => Ok(private_text("Choose an emote stack subcommand.")),
      },
      None => Ok(private_text(MEMBERS_ONLY)),
    };
    command
      .create_response(http, or_private_error(response))
      .await?;
    Ok(())
  }

  /// Suggests names from the caller's private library for the Post subcommand.
  pub(super) async fn complete_stacks(
    &self,
    response: CreateAutocompleteResponse,
    command: &CommandInteraction,
    query: &str,
  ) -> CreateAutocompleteResponse {
    let (Some(scope), Some((POST, _))) = (
      scope(command.guild_id, command.member.as_deref()),
      subcommand(&command.data.options),
    ) else {
      return response;
    };
    match within_lookup(self.application.stack_names(scope, query)).await {
      Ok(names) => names.into_iter().fold(response, |choices, name| {
        choices.add_string_choice(name.as_str(), name.as_str())
      }),
      Err(_error) => response,
    }
  }

  /// Defers a modal privately and replaces the loading message with the draft preview.
  ///
  /// # Errors
  ///
  /// Returns an error if Discord rejects an interaction callback or edit.
  pub(super) async fn stack_modal(
    &self,
    http: &Http,
    modal: &ModalInteraction,
    token: &str,
  ) -> Result<()> {
    let Some(scope) = scope(modal.guild_id, modal.member.as_ref()) else {
      modal
        .create_response(http, private_text(MEMBERS_ONLY))
        .await?;
      return Ok(());
    };
    modal.defer_ephemeral(http).await?;
    let fields = views::submitted_fields(&modal.data.components);
    let result = self
      .application
      .preview_stack(
        scope,
        token,
        fields,
        self.cache.as_ref(),
        modal.attachment_size_limit as usize,
      )
      .await;
    let response = result.map_or_else(|error| edit_text(failure(&error)), views::preview);
    modal.edit_response(http, response).await?;
    Ok(())
  }

  /// Routes scoped stack buttons to the browser, editor, or confirmed mutation.
  ///
  /// # Errors
  ///
  /// Returns an error if Discord rejects a response, acknowledgement, or edit.
  pub(super) async fn stack_button(
    &self,
    http: &Http,
    button: &ComponentInteraction,
    control: &str,
  ) -> Result<()> {
    let Some(scope) = scope(button.guild_id, button.member.as_ref()) else {
      button
        .create_response(http, private_text(MEMBERS_ONLY))
        .await?;
      return Ok(());
    };
    let Some((action, token)) = Action::parse(control) else {
      button
        .create_response(http, private_text(StackProblem::Stale.to_string()))
        .await?;
      return Ok(());
    };
    if matches!(action, Action::Save | Action::Confirm) {
      return self
        .apply_stack_button(http, button, scope, action, token)
        .await;
    }
    let response = self.stack_button_response(scope, action, token).await;
    button
      .create_response(http, or_private_error(response))
      .await?;
    Ok(())
  }

  /// Builds the immediate response for navigation or an additional confirmation step.
  ///
  /// # Errors
  ///
  /// Returns a problem for inaccessible or stale controls and for failed browser reads.
  async fn stack_button_response(
    &self,
    scope: StackScope,
    action: Action,
    token: &str,
  ) -> Result<CreateInteractionResponse> {
    match action {
      Action::Previous => self.navigate_stacks(scope, token, PageMove::Previous).await,
      Action::Next => self.navigate_stacks(scope, token, PageMove::Next).await,
      Action::Refresh => self.navigate_stacks(scope, token, PageMove::Refresh).await,
      Action::Edit => self
        .application
        .edit_stack_on_page(scope, token)
        .map(views::editor),
      Action::Delete => self
        .application
        .open_stack_deletion(scope, token)
        .map(|prompt| private(views::deletion(&prompt))),
      Action::EditDraft => self
        .application
        .edit_stack_draft(scope, token)
        .map(views::editor),
      Action::Cancel => {
        self.application.cancel_stack_deletion(scope, token)?;
        Ok(CreateInteractionResponse::UpdateMessage(
          views::message("Deletion canceled.").components(Vec::new()),
        ))
      }
      Action::Save | Action::Confirm => Err(StackProblem::Stale.into()),
    }
  }

  /// Replaces the private browser page using a fresh library read.
  ///
  /// # Errors
  ///
  /// Returns an error if the page is stale or the read fails.
  async fn navigate_stacks(
    &self,
    scope: StackScope,
    token: &str,
    movement: PageMove,
  ) -> Result<CreateInteractionResponse> {
    let page = within_lookup(self.application.move_stack_page(scope, token, movement)).await?;
    Ok(CreateInteractionResponse::UpdateMessage(views::page(page)))
  }

  /// Acknowledges a mutation before I/O and replaces its controls on a settled result.
  ///
  /// # Errors
  ///
  /// Returns an error if Discord rejects the acknowledgement, edit, or private followup.
  async fn apply_stack_button(
    &self,
    http: &Http,
    button: &ComponentInteraction,
    scope: StackScope,
    action: Action,
    token: &str,
  ) -> Result<()> {
    button.defer(http).await?;
    let result = match action {
      Action::Save => self
        .application
        .save_stack_draft(scope, token)
        .await
        .map(|result| match result {
          StackSave::Saved(version) => {
            edit_text(format!("Saved emote stack “{}”.", version.name.as_str()))
          }
          StackSave::Retry { error, token } => {
            edit_text(failure(&error)).components(views::draft_controls(&token, false))
          }
        }),
      Action::Confirm => self
        .application
        .confirm_stack_deletion(scope, token)
        .await
        .map(|()| edit_text("Deleted your saved emote stack.")),
      _ => Err(StackProblem::Stale.into()),
    };
    match result {
      Ok(response) => {
        button.edit_response(http, response).await?;
      }
      Err(error) => {
        button
          .create_followup(
            http,
            CreateInteractionResponseFollowup::new()
              .allowed_mentions(CreateAllowedMentions::new())
              .ephemeral(true)
              .content(failure(&error)),
          )
          .await?;
      }
    }
    Ok(())
  }
}

/// Reads the only top-level slash option and its subcommand arguments.
fn subcommand(options: &[CommandDataOption]) -> Option<(&str, &[CommandDataOption])> {
  let [command] = options else { return None };
  let CommandDataOptionValue::SubCommand(arguments) = &command.value else {
    return None;
  };
  Some((command.name.as_str(), arguments))
}

/// Uses authenticated interaction membership and channel access to identify the library.
fn scope(guild: Option<GuildId>, member: Option<&Member>) -> Option<StackScope> {
  let (guild, member) = (guild?, member?);
  if member.guild_id != guild
    || member.pending
    || !allows(member.permissions, Permissions::VIEW_CHANNEL)
  {
    return None;
  }
  Some(StackScope {
    guild: guild.into(),
    owner: member.user.id.into(),
  })
}

/// Checks effective permission bits, accounting for Discord's administrator privilege.
fn allows(permissions: Option<Permissions>, required: Permissions) -> bool {
  permissions
    .is_some_and(|permissions| permissions.administrator() || permissions.contains(required))
}

/// Waits for a bounded local read before using the initial response.
///
/// # Errors
///
/// Returns the underlying error or the lookup deadline.
async fn within_lookup<T>(work: impl Future<Output = Result<T>>) -> Result<T> {
  tokio::time::timeout(LOOKUP_WAIT, work).await?
}

/// Maps a stack error to private Discord text without exposing internal details.
fn failure(error: &anyhow::Error) -> String {
  if let Some(problem) = error.downcast_ref::<StackProblem>() {
    return problem.to_string();
  }
  if error.is::<tokio::time::error::Elapsed>() {
    return "The emote stack request timed out. Try again.".into();
  }
  tracing::warn!(%error, message = "emote stack command failed");
  "Could not complete that emote stack request.".into()
}

/// Fills the immediate interaction response with a private error if the action failed.
fn or_private_error(response: Result<CreateInteractionResponse>) -> CreateInteractionResponse {
  response.unwrap_or_else(|error| private_text(failure(&error)))
}

/// Sends a fresh private message for an interaction.
fn private(
  message: serenity::builder::CreateInteractionResponseMessage,
) -> CreateInteractionResponse {
  CreateInteractionResponse::Message(message.ephemeral(true))
}

/// Sends a private explanation before any deferral.
fn private_text(text: impl Into<String>) -> CreateInteractionResponse {
  private(views::message(text))
}

/// Writes text to a private response and clears obsolete controls.
fn edit_text(text: impl Into<String>) -> EditInteractionResponse {
  EditInteractionResponse::new()
    .allowed_mentions(CreateAllowedMentions::new())
    .content(text)
    .components(Vec::new())
}

#[cfg(test)]
mod tests;
