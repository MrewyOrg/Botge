//! Slash, component, modal, and prefix dispatch for one process.

mod analysis;
mod autocomplete;
mod chemistry;
mod clear;
mod compose;
mod gauge;
mod orbital;
mod persona;
mod prefix;
mod quantum;
mod quotes;
mod registration;
mod robotics;
mod shortcuts;
mod stacks;

use std::{num::NonZeroU64, sync::Arc};

use anyhow::Result;
use serenity::{
  all::{
    CommandDataOption, CommandDataOptionValue, CommandInteraction, ComponentInteraction,
    ModalInteraction,
  },
  builder::{CreateAllowedMentions, CreateAttachment, EditInteractionResponse},
  http::Http,
};
use url::Url;

use botge_analysis::AnalysisClient;
use botge_app::Application;
use botge_chemistry::ChemistryClient;
use botge_orbital::OrbitalClient;
use botge_quantum::QuantumClient;
use botge_robotics::RoboticsClient;

use compose::render_reply;
use shortcuts::shortcuts;

/// Commands registered in every deployment; `/quantum-emote` follows them when configured.
const NAMES: [&str; 8] = [
  "emote-compose",
  "emote-shortcuts",
  clear::NAME,
  quotes::POST,
  quotes::LIST,
  quotes::SAVE,
  quotes::DELETE,
  stacks::NAME,
];

/// Dispatches Discord interactions and shares one render slot across reply paths.
#[derive(Debug)]
pub struct Commands {
  application: Arc<Application>,
  cache: Option<Url>,
  quantum: Option<QuantumClient>,
  chemistry: Option<ChemistryClient>,
  analysis: Option<AnalysisClient>,
  robotics: Option<RoboticsClient>,
  orbital: Option<OrbitalClient>,
}

use botge_app::Composition as Answer;

impl Commands {
  /// Shares the catalog and optional cache URL across slash and message replies.
  #[must_use]
  pub const fn new(application: Arc<Application>, cache: Option<Url>) -> Self {
    Self {
      application,
      cache,
      quantum: None,
      chemistry: None,
      analysis: None,
      robotics: None,
      orbital: None,
    }
  }

  /// Enables `/quantum-emote`, which draws through `client`'s sidecar.
  #[must_use]
  pub fn with_quantum(mut self, client: QuantumClient) -> Self {
    self.quantum = Some(client);
    self
  }

  /// Enables `/react-emote`, which runs organic reactions through `client`'s sidecar.
  #[must_use]
  pub fn with_chemistry(mut self, client: ChemistryClient) -> Self {
    self.chemistry = Some(client);
    self
  }

  /// Enables `/path-emote` and `/gauge-emote`, which sample harmonic worldlines and plaquette
  /// mosaics through `client`'s sidecar.
  #[must_use]
  pub fn with_analysis(mut self, client: AnalysisClient) -> Self {
    self.analysis = Some(client);
    self
  }

  /// Enables `/robot-emote`, which composes emotes through `client`'s sidecar.
  #[must_use]
  pub fn with_robotics(mut self, client: RoboticsClient) -> Self {
    self.robotics = Some(client);
    self
  }

  /// Enables `/orbit-emote`, which simulates chaotic three-body motion through `client`'s sidecar.
  #[must_use]
  pub fn with_orbital(mut self, client: OrbitalClient) -> Self {
    self.orbital = Some(client);
    self
  }

  /// Names of the commands this process registers and answers, in registration order.
  fn names(&self) -> impl Iterator<Item = &'static str> {
    NAMES
      .into_iter()
      .chain(self.quantum.as_ref().map(|_| quantum::NAME))
      .chain(self.chemistry.as_ref().map(|_| chemistry::NAME))
      .chain(self.analysis.as_ref().map(|_| analysis::NAME))
      .chain(self.analysis.as_ref().map(|_| gauge::NAME))
      .chain(self.robotics.as_ref().map(|_| robotics::NAME))
      .chain(self.orbital.as_ref().map(|_| orbital::NAME))
  }

  /// Updates Botge's global commands, including `/quantum-emote` only when it is configured.
  ///
  /// # Errors
  ///
  /// Returns Discord HTTP failures while creating or deleting global commands.
  pub async fn register(&self, http: &Http) -> Result<()> {
    registration::register(http, &self.names().collect::<Vec<_>>()).await
  }

  /// Defers emote replies while rendering. The clear command opens its confirmation modal directly.
  ///
  /// # Errors
  ///
  /// Returns Discord HTTP errors while acknowledging, opening a confirmation, or editing a reply.
  /// Rendering and input failures are converted to reply text by `render_reply`; quantum draw
  /// failures are sent as ephemeral followups.
  pub async fn respond(&self, http: &Http, command: CommandInteraction) -> Result<()> {
    if !self.names().any(|name| name == command.data.name) {
      return Ok(());
    }
    self.application.metrics().command(&command.data.name);
    if command.data.name == clear::NAME {
      return clear::open(http, &command).await;
    }
    if matches!(
      command.data.name.as_str(),
      quotes::POST | quotes::LIST | quotes::SAVE | quotes::DELETE
    ) {
      return self.quote_command(http, &command).await;
    }
    if command.data.name == stacks::NAME {
      return self.respond_stack(http, &command).await;
    }
    command.defer(http).await?;
    if let Some(client) = &self.quantum
      && command.data.name == quantum::NAME
    {
      return self.respond_quantum(http, &command, client).await;
    }
    if let Some(client) = &self.chemistry
      && command.data.name == chemistry::NAME
    {
      return self.respond_chemistry(http, &command, client).await;
    }
    if let Some(client) = &self.analysis
      && command.data.name == analysis::NAME
    {
      return self.respond_analysis(http, &command, client).await;
    }
    if let Some(client) = &self.analysis
      && command.data.name == gauge::NAME
    {
      return self.respond_gauge(http, &command, client).await;
    }
    if let Some(client) = &self.robotics
      && command.data.name == robotics::NAME
    {
      return self.respond_robotics(http, &command, client).await;
    }
    if let Some(client) = &self.orbital
      && command.data.name == orbital::NAME
    {
      return self.respond_orbital(http, &command, client).await;
    }
    let guild = command
      .guild_id
      .and_then(|guild| NonZeroU64::new(guild.get()));
    let answer = render_reply(self.answer(
      &command.data.name,
      &command.data.options,
      guild,
      NonZeroU64::new(command.user.id.get()),
    ))
    .await;
    let response = EditInteractionResponse::new().allowed_mentions(CreateAllowedMentions::new());
    let response = match answer {
      Answer::Text(text) => response.content(text),
      Answer::Image(image) if image.bytes.len() > command.attachment_size_limit as usize => response
        .content(persona::soft(
          "The rendered image exceeds Discord's upload limit for this interaction. Try a smaller size.",
        )),
      Answer::Image(image) => {
        response.new_attachment(CreateAttachment::bytes(image.bytes, image.filename))
      }
    };
    command.edit_response(http, response).await?;
    Ok(())
  }

  /// Routes stack forms, quote forms, and message-cleanup confirmations to their handlers.
  ///
  /// # Errors
  ///
  /// Propagates Discord response failures and message-cleanup failures.
  pub async fn modal(&self, http: &Http, modal: ModalInteraction) -> Result<()> {
    if let Some(token) = stacks::form_token(&modal.data.custom_id) {
      return self.stack_modal(http, &modal, token).await;
    }
    if let Some(token) = quotes::form_token(&modal.data.custom_id) {
      return self.quote_modal(http, &modal, token).await;
    }
    clear::confirm(http, modal).await
  }

  /// Routes component interactions to the stack or quote workflow.
  ///
  /// # Errors
  ///
  /// Returns an error if Discord rejects the component response.
  pub async fn component(&self, http: &Http, button: ComponentInteraction) -> Result<()> {
    if let Some(control) = stacks::button_control(&button.data.custom_id) {
      return self.stack_button(http, &button, control).await;
    }
    self.quote_button(http, button).await
  }

  /// Builds an answer from slash command options without sending it to Discord.
  ///
  /// # Errors
  ///
  /// Returns catalog, preference, download, or rendering failures. Invalid user input is
  /// represented by [`Answer::Text`] without sending a Discord response.
  async fn answer(
    &self,
    command: &str,
    options: &[CommandDataOption],
    guild: Option<NonZeroU64>,
    user: Option<NonZeroU64>,
  ) -> Result<Answer> {
    match command {
      "emote-shortcuts" => {
        let emotes = self.application.catalog(guild).await?;
        let input = string(options, "emotes").unwrap_or_default().to_owned();
        // Ambiguous catalogs can require many substring comparisons. Keep that CPU work
        // off gateway/API executor threads while retaining shared snapshot ownership.
        let reply = tokio::task::spawn_blocking(move || shortcuts(&emotes, &input)).await?;
        Ok(Answer::Text(reply))
      }
      "emote-compose" => {
        let Some(input) = string(options, "emotes") else {
          return Ok(Answer::Text(
            "Enter emote names or Discord image links.".into(),
          ));
        };
        let size = match option(options, "size") {
          Some(CommandDataOptionValue::Integer(size)) => {
            let Ok(size @ 1..=4) = u16::try_from(*size) else {
              return Ok(Answer::Text("Choose a provider size from 1 to 4.".into()));
            };
            Some(size)
          }
          _ => flag(options, "fullsize").then_some(4),
        };
        let fit = if flag(options, "stretch") {
          botge_app::Fit::Stretch
        } else {
          botge_app::Fit::Natural
        };
        self.compose(input, guild, user, size, fit).await
      }
      _ => Ok(Answer::Text("This command is unavailable.".into())),
    }
  }
}

/// Looks up the value Discord sent for a named option.
fn option<'a>(options: &'a [CommandDataOption], name: &str) -> Option<&'a CommandDataOptionValue> {
  options
    .iter()
    .find(|option| option.name == name)
    .map(|option| &option.value)
}

/// Reads the only top-level slash option and its subcommand arguments.
fn subcommand(options: &[CommandDataOption]) -> Option<(&str, &[CommandDataOption])> {
  let [command] = options else { return None };
  let CommandDataOptionValue::SubCommand(arguments) = &command.value else {
    return None;
  };
  Some((command.name.as_str(), arguments))
}

/// Returns the option only when Discord supplied a string.
fn string<'a>(options: &'a [CommandDataOption], name: &str) -> Option<&'a str> {
  match option(options, name) {
    Some(CommandDataOptionValue::String(value)) => Some(value.as_str()),
    _ => None,
  }
}

/// Reads an optional boolean option, defaulting to `false`.
fn flag(options: &[CommandDataOption], name: &str) -> bool {
  matches!(
    option(options, name),
    Some(CommandDataOptionValue::Boolean(true))
  )
}

#[cfg(test)]
mod tests;
