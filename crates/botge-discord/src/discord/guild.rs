//! Guild membership, role and voice-channel answers for the Activity API.

use std::num::NonZeroU64;

use futures_util::{StreamExt as _, TryStreamExt as _};
use serenity::all::{ChannelType, Guild, GuildId, Member, Permissions};

use botge_app::access::{
  AccessError as ApiError, AccessToken, Credential, FailureKind, GuildAccess, GuildRole,
  Membership, SharedGuild, VoiceChannel,
};

use super::{DiscordAccess, GUILD_LOOKUPS, MAX_LISTED_GUILDS, STARTING};

/// Reports the caller's administrator status and, for administrators, the selectable roles.
fn membership_in(guild: &Guild, member: &Member) -> Membership {
  let administrator = guild.member_permissions(member).administrator();
  let mut roles = Vec::new();
  if administrator {
    // Exclude @everyone and integration-managed roles from the selectable roles.
    roles.extend(
      guild
        .roles
        .values()
        .filter(|role| role.id.get() != guild.id.get() && !role.managed),
    );
    roles.sort_unstable_by_key(|role| (std::cmp::Reverse(role.position), role.id));
  }
  Membership {
    administrator,
    roles: member.roles.iter().map(ToString::to_string).collect(),
    available_roles: roles
      .into_iter()
      .map(|role| GuildRole {
        id: role.id.to_string(),
        name: role.name.clone(),
      })
      .collect(),
  }
}

/// Describes a cached server for the caller's server picker.
fn shared_guild(guild: &Guild, member: &Member) -> SharedGuild {
  SharedGuild {
    id: guild.id.to_string(),
    name: guild.name.clone(),
    icon: guild.icon_url(),
    administrator: guild.member_permissions(member).administrator(),
  }
}

/// Lists the voice channels Botge can view and join, sorted as Discord shows them.
///
/// # Errors
///
/// Returns a forbidden error unless `member` administers the guild.
fn voice_choices(
  guild: &Guild,
  member: &Member,
  bot: &Member,
) -> Result<Vec<VoiceChannel>, ApiError> {
  if !guild.member_permissions(member).administrator() {
    return Err(ApiError::FORBIDDEN);
  }
  // Evaluate the bot's channel-specific permissions, including Discord overrides.
  let mut channels: Vec<_> = guild
    .channels
    .values()
    .filter(|channel| {
      channel.kind == ChannelType::Voice
        && guild
          .user_permissions_in(channel, bot)
          .contains(Permissions::VIEW_CHANNEL | Permissions::CONNECT)
    })
    .collect();
  channels.sort_unstable_by_key(|channel| (channel.position, channel.id));
  Ok(
    channels
      .into_iter()
      .map(|channel| VoiceChannel {
        id: channel.id.to_string(),
        name: channel.name.clone(),
      })
      .collect(),
  )
}

impl GuildAccess for DiscordAccess {
  async fn exchange_code(&self, code: &str) -> Result<AccessToken, ApiError> {
    self.exchange_code(code).await
  }

  /// Resolves the OAuth caller without requesting guild details.
  ///
  /// # Errors
  ///
  /// Returns credential, Discord transport, or identity-decoding errors from `identify`.
  async fn user_id(&self, credential: &Credential) -> Result<NonZeroU64, ApiError> {
    NonZeroU64::new(self.identify(credential).await?.get()).ok_or(ApiError::UNAUTHORIZED)
  }

  /// Fetches the caller's membership and returns role choices only to administrators.
  ///
  /// # Errors
  ///
  /// Returns credential errors or failures reading the current guild and member. Missing
  /// or inaccessible Discord records become membership-denial errors.
  async fn membership(
    &self,
    guild: NonZeroU64,
    credential: &Credential,
  ) -> Result<Membership, ApiError> {
    let user = self.identify(credential).await?;
    let guild = GuildId::new(guild.get());
    let member = self.member(guild, user).await?;
    self.read_guild(guild, |cached| membership_in(cached, &member))
  }

  /// Lists voice channels where Botge has both View Channel and Connect permissions.
  ///
  /// # Errors
  ///
  /// Returns an error for invalid credentials, insufficient administrator access, or failed
  /// Discord guild or member lookups.
  async fn voice_channels(
    &self,
    guild: NonZeroU64,
    credential: &Credential,
  ) -> Result<Vec<VoiceChannel>, ApiError> {
    let user = self.identify(credential).await?;
    let guild = GuildId::new(guild.get());
    let (member, bot) =
      tokio::try_join!(self.member(guild, user), self.member(guild, self.bot_user))?;
    self.read_guild(guild, |cached| voice_choices(cached, &member, &bot))?
  }

  /// Checks the caller's membership in each server the gateway has delivered.
  ///
  /// Cached members answer at once. Others are fetched over REST, four at a time,
  /// and share the member and denial windows of [`Self::membership`]. At most
  /// 200 servers are checked, in ID order.
  ///
  /// # Errors
  ///
  /// Returns credential errors, a starting error before the gateway is ready, and REST failures
  /// other than a membership denial.
  async fn guilds(&self, credential: &Credential) -> Result<Vec<SharedGuild>, ApiError> {
    let user = self.identify(credential).await?;
    if !*self.ready.borrow() {
      return Err(STARTING);
    }
    let mut ids: Vec<_> = self
      .gateway
      .guilds()
      .into_iter()
      .filter(|id| self.gateway.guild(*id).is_some())
      .collect();
    ids.sort_unstable();
    ids.truncate(MAX_LISTED_GUILDS);
    let found: Vec<Option<SharedGuild>> = futures_util::stream::iter(ids)
      .map(|id| async move {
        match self.member(id, user).await {
          Ok(member) => Ok(
            self
              .read_guild(id, |guild| shared_guild(guild, &member))
              .ok(),
          ),
          Err(error) if error.0 == FailureKind::PermissionDenied => Ok(None),
          Err(error) => Err(error),
        }
      })
      .buffer_unordered(GUILD_LOOKUPS)
      .try_collect()
      .await?;
    let mut guilds: Vec<_> = found.into_iter().flatten().collect();
    guilds.sort_by_cached_key(|guild| (guild.name.to_lowercase(), guild.id.clone()));
    Ok(guilds)
  }
}

/// Maps inaccessible guild or member records to the Activity's membership error.
pub(super) fn guild_access_error(error: serenity::Error) -> ApiError {
  if matches!(&error, serenity::Error::Http(http) if http.status_code().is_some_and(|code| matches!(code.as_u16(), 403 | 404)))
  {
    return ApiError::NOT_MEMBER;
  }
  ApiError::upstream(error)
}
