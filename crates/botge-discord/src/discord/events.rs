//! Gateway callbacks that route interactions to commands and track readiness.

use std::sync::Arc;

use serenity::{
  all::{
    CommandInteraction, ComponentInteraction, Context, EventHandler, GuildId, Interaction, Member,
    Message, ModalInteraction, Ready,
  },
  async_trait,
  http::Http,
};
use tokio::sync::{Notify, watch};

use super::MemberCache;

/// Discord interaction and prefix callbacks invoked by the gateway.
///
/// [`Events`] stores one handler and forwards ready, interaction, and message callbacks to it.
pub trait InteractionHandler: std::fmt::Debug + Send + Sync {
  /// Replaces the bot's global commands with the handler's current set.
  ///
  /// # Errors
  ///
  /// Returns the handler's registration failure.
  fn register(&self, http: &Http) -> impl Future<Output = anyhow::Result<()>> + Send;

  /// Answers one slash command.
  ///
  /// # Errors
  ///
  /// Returns the handler's reply failure.
  fn respond(
    &self,
    http: &Http,
    command: CommandInteraction,
  ) -> impl Future<Output = anyhow::Result<()>> + Send;

  /// Returns choices for one slash-command option.
  ///
  /// # Errors
  ///
  /// Returns the handler's autocomplete failure.
  fn autocomplete(
    &self,
    http: &Http,
    command: CommandInteraction,
  ) -> impl Future<Output = anyhow::Result<()>> + Send;

  /// Answers one button or select interaction.
  ///
  /// # Errors
  ///
  /// Returns the handler's component failure.
  fn component(
    &self,
    http: &Http,
    button: ComponentInteraction,
  ) -> impl Future<Output = anyhow::Result<()>> + Send;

  /// Answers one submitted modal.
  ///
  /// # Errors
  ///
  /// Returns the handler's modal failure.
  fn modal(
    &self,
    http: &Http,
    modal: ModalInteraction,
  ) -> impl Future<Output = anyhow::Result<()>> + Send;

  /// Replies to one gateway message when it is a prefix command.
  ///
  /// # Errors
  ///
  /// Returns the handler's message-reply failure.
  fn respond_message(
    &self,
    http: &Http,
    message: &Message,
  ) -> impl Future<Output = anyhow::Result<()>> + Send;
}

/// Gateway callbacks and the shared state used to start or reconcile workers.
#[derive(Debug)]
pub struct Events<H: InteractionHandler> {
  /// Interaction and prefix command adapter.
  pub commands: H,
  /// Whether Ready events may register managed commands.
  pub register_commands: bool,
  /// Records the first successful registration. A failed attempt can retry on a later Ready event.
  pub registration: tokio::sync::OnceCell<()>,
  /// Gateway readiness shared with health and background workers.
  pub ready: watch::Sender<bool>,
  /// Wakes voice reconciliation after gateway events.
  pub voice_changed: Arc<Notify>,
  /// REST member records shared with [`Gateway::members`](super::Gateway::members); member
  /// removals evict them.
  pub members: MemberCache,
}

impl<H: InteractionHandler> Events<H> {
  /// Invalidates readiness during reconnects; only Ready or Resumed may restore it.
  pub(super) fn set_gateway_stage(&self, stage: serenity::gateway::ConnectionStage) {
    if stage != serenity::gateway::ConnectionStage::Connected {
      self.ready.send_replace(false);
    }
  }
}

#[async_trait]
impl<H: InteractionHandler> EventHandler for Events<H> {
  /// Signals readiness and attempts global registration if the operator enabled it.
  async fn ready(&self, ctx: Context, data_about_bot: Ready) {
    tracing::info!(user = %data_about_bot.user.id, message = "Discord gateway ready");
    self.ready.send_replace(true);
    self.voice_changed.notify_one();
    if self.register_commands
      && let Err(error) = self
        .registration
        .get_or_try_init(|| self.commands.register(&ctx.http))
        .await
    {
      tracing::error!(%error, message = "could not register Discord commands");
    }
  }

  /// Dispatches supported interactions and logs reply failures at the gateway boundary.
  async fn interaction_create(&self, ctx: Context, interaction: Interaction) {
    let result = match interaction {
      Interaction::Command(command) => self.commands.respond(&ctx.http, command).await,
      Interaction::Autocomplete(command) => self.commands.autocomplete(&ctx.http, command).await,
      Interaction::Component(button) => self.commands.component(&ctx.http, button).await,
      Interaction::Modal(modal) => self.commands.modal(&ctx.http, modal).await,
      _ => return,
    };
    if let Err(error) = result {
      tracing::warn!(%error, message = "could not respond to interaction");
    }
  }

  /// Passes gateway messages through the prefix reply handler.
  async fn message(&self, ctx: Context, new_message: Message) {
    if let Err(error) = self.commands.respond_message(&ctx.http, &new_message).await {
      tracing::warn!(%error, message = "could not reply to emote message");
    }
  }

  /// Forgets a member who left, was kicked or was banned, so the Activity API stops trusting
  /// their REST record. Discord sends this event for bans too, under `GUILD_MEMBERS`.
  async fn guild_member_removal(
    &self,
    _context: Context,
    guild_id: GuildId,
    user: serenity::all::User,
    _member_data_if_available: Option<Member>,
  ) {
    self.members.forget(guild_id, user.id);
  }

  /// Wakes voice reconciliation after a gateway resume.
  async fn resume(&self, _context: Context, _event: serenity::all::ResumedEvent) {
    self.ready.send_replace(true);
    self.voice_changed.notify_one();
  }

  /// Removes readiness while the single gateway shard reconnects; Ready/Resumed restores it.
  async fn shard_stage_update(
    &self,
    _context: Context,
    event: serenity::gateway::ShardStageUpdateEvent,
  ) {
    self.set_gateway_stage(event.new);
  }
}
