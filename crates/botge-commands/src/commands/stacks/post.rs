//! Checks channel permissions and publishes only successful saved-stack renders.

use anyhow::Result;
use botge_app::{COMPOSITION_DEADLINE, Composition};
use botge_domain::stacks::StackScope;
use serenity::{
  all::{ChannelType, CommandInteraction, MessageFlags, Nonce, Permissions, Timestamp, UserId},
  builder::{CreateAllowedMentions, CreateAttachment, CreateMessage},
  http::Http,
};

use super::{allows, edit_text, failure, private_text};
use crate::commands::{Commands, persona};

impl Commands {
  /// Defers privately, renders the selected stack, then sends one attachment to the channel.
  ///
  /// # Errors
  ///
  /// Returns an error if Discord rejects the initial callback or final status edit.
  pub(super) async fn post_stack(
    &self,
    http: &Http,
    command: &CommandInteraction,
    scope: StackScope,
    name: &str,
  ) -> Result<()> {
    if let Some(reason) = posting_denial(command) {
      command
        .create_response(http, private_text(persona::soft(reason)))
        .await?;
      return Ok(());
    }
    command.defer_ephemeral(http).await?;
    let text = self.publish_stack(http, command, scope, name).await;
    command.edit_response(http, edit_text(text)).await?;
    Ok(())
  }

  /// Renders and uploads the image, keeping all intermediate outcomes private.
  async fn publish_stack(
    &self,
    http: &Http,
    command: &CommandInteraction,
    scope: StackScope,
    name: &str,
  ) -> String {
    let output = tokio::time::timeout(
      COMPOSITION_DEADLINE,
      self
        .application
        .render_saved_stack(scope, name, self.cache.as_ref()),
    )
    .await;
    let image = match output {
      Ok(Ok(Composition::Image(image))) => image,
      Ok(Ok(Composition::Text(reason))) => return persona::soft(reason),
      Ok(Err(error)) => return persona::soft(failure(&error)),
      Err(elapsed) => return persona::soft(failure(&elapsed.into())),
    };
    if image.bytes.len() > command.attachment_size_limit as usize {
      return persona::soft(
        "This stack is over Discord's upload limit here... try a smaller scale.",
      );
    }
    let author = UserId::from(scope.owner);
    let message = CreateMessage::new()
      .content(format!("<@{author}>"))
      .allowed_mentions(CreateAllowedMentions::new().users([author]))
      .flags(MessageFlags::SUPPRESS_NOTIFICATIONS)
      .nonce(Nonce::String(command.id.to_string()))
      .enforce_nonce(true)
      .add_file(CreateAttachment::bytes(image.bytes, image.filename));
    match command.channel_id.send_message(http, message).await {
      Ok(_message) => persona::calm("Posted your emote stack..."),
      Err(error) => {
        tracing::warn!(%error, message = "could not post an emote stack");
        persona::soft("I couldn't post that stack here... check channel permissions and try again.")
      }
    }
  }
}

/// Checks the caller and bot permissions from the invocation before a channel upload.
fn posting_denial(command: &CommandInteraction) -> Option<&'static str> {
  let Some(channel) = &command.channel else {
    return Some("Could not verify the permissions for this channel.");
  };
  let send = match channel.kind {
    ChannelType::Text | ChannelType::News => Permissions::SEND_MESSAGES,
    ChannelType::NewsThread | ChannelType::PublicThread | ChannelType::PrivateThread
      if channel
        .thread_metadata
        .is_some_and(|thread| !thread.archived) =>
    {
      Permissions::SEND_MESSAGES_IN_THREADS
    }
    _ => return Some("Post your stack in a server text channel or an open thread."),
  };
  let required = Permissions::VIEW_CHANNEL | Permissions::ATTACH_FILES | send;
  let actor_can_post = command.member.as_deref().is_some_and(|member| {
    let timed_out = member
      .communication_disabled_until
      .is_some_and(|until| until > Timestamp::now());
    !timed_out && allows(member.permissions, required)
  });
  if !actor_can_post {
    return Some("You need permission to send messages and attach files here.");
  }
  if !allows(command.app_permissions, required) {
    return Some("I need permission to send messages and attach files here...");
  }
  None
}
