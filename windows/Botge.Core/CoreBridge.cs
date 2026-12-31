using Ffi = uniffi.botge_client_uniffi;

namespace Botge;

internal static class CoreBridge
{
    public static ApiFailure ToApiFailure(Ffi.ApiErrorKind kind) => kind switch
    {
        Ffi.ApiErrorKind.OAuthExpired => ApiFailure.SignedOut,
        Ffi.ApiErrorKind.InvalidInput or Ffi.ApiErrorKind.Conflict => ApiFailure.Rejected,
        Ffi.ApiErrorKind.Forbidden => ApiFailure.PermissionDenied,
        Ffi.ApiErrorKind.NotFound => ApiFailure.NotFound,
        Ffi.ApiErrorKind.RateLimited => ApiFailure.Busy,
        Ffi.ApiErrorKind.Unavailable => ApiFailure.Unavailable,
        Ffi.ApiErrorKind.Network => ApiFailure.Network,
        Ffi.ApiErrorKind.Malformed => ApiFailure.Malformed,
        _ => ApiFailure.Malformed,
    };

    public static ApiException ToApiException(Ffi.BotgeCoreException exception) => exception switch
    {
        Ffi.BotgeCoreException.Api api => new ApiException(ToApiFailure(api.kind), api.detail),
        Ffi.BotgeCoreException.Malformed malformed => new ApiException(ApiFailure.Malformed, malformed.detail),
        Ffi.BotgeCoreException.Validation validation => new ApiException(ApiFailure.Rejected, validation.detail),
        _ => new ApiException(ApiFailure.Malformed, exception.Message),
    };

    public static LoginException ToLoginException(Ffi.BotgeCoreException exception) => exception switch
    {
        Ffi.BotgeCoreException.Token token => new LoginException(
            token.kind switch
            {
                Ffi.TokenErrorKind.Rejected => LoginFailure.Rejected,
                Ffi.TokenErrorKind.RateLimited or Ffi.TokenErrorKind.Unavailable => LoginFailure.Network,
                Ffi.TokenErrorKind.Malformed => LoginFailure.Malformed,
                _ => LoginFailure.Malformed,
            },
            token.detail),
        Ffi.BotgeCoreException.OAuthCallback callback => callback.kind switch
        {
            Ffi.OAuthCallbackErrorKind.StateMismatch => new LoginException(LoginFailure.StateMismatch),
            Ffi.OAuthCallbackErrorKind.Denied => new LoginException(
                LoginFailure.Denied,
                callback.detail.StartsWith("Discord authorization denied: ", StringComparison.Ordinal)
                    ? callback.detail["Discord authorization denied: ".Length..]
                    : callback.detail),
            Ffi.OAuthCallbackErrorKind.InvalidUrl or Ffi.OAuthCallbackErrorKind.MissingCode =>
                new LoginException(LoginFailure.Malformed),
            _ => new LoginException(LoginFailure.Malformed),
        },
        _ => new LoginException(LoginFailure.Malformed, exception.Message),
    };

    public static SharedGuild FromFfi(Ffi.SharedGuild guild) => new(
        guild.Id,
        guild.Name,
        guild.Icon is not null && Uri.TryCreate(guild.Icon, UriKind.Absolute, out var uri) ? uri : null,
        guild.Administrator);

    public static CatalogEmote FromFfi(Ffi.CatalogEmote emote) => new()
    {
        Name = emote.Name,
        Source = EmoteSource.SevenTv,
        Image = emote.Image,
        Preview = emote.Preview,
        IsAnimated = emote.Animated,
        IsOverlay = emote.Overlaying,
        Tags = emote.Tags,
        IsAdded = emote.Added,
        SevenTvId = emote.SevenTvId,
        ComposeToken = emote.ComposeToken,
    };

    public static Ffi.CatalogEmote ToFfi(CatalogEmote emote) => new(
        emote.Name,
        emote.Source == EmoteSource.SevenTv ? "7TV" : emote.Source.ToString(),
        emote.Image,
        emote.Preview,
        emote.IsAnimated,
        emote.IsOverlay,
        [.. emote.Tags],
        emote.IsAdded,
        emote.SevenTvId,
        emote.ComposeToken);

    public static Ffi.DiscoveryEmote ToFfiDiscovery(CatalogEmote emote) => new(
        emote.SevenTvId ?? "",
        emote.Name,
        emote.Image,
        emote.Preview,
        emote.IsAnimated,
        emote.IsOverlay,
        [.. emote.Tags]);

    public static Catalog FromFfi(Ffi.CatalogPage page) => new(
        [.. page.Emotes.Select(FromFfi)],
        page.CanManageEmotes,
        page.CanComposeDiscovery);

    public static Ffi.CatalogPage ToFfi(Catalog catalog) => new(
        "",
        [.. catalog.Emotes.Select(ToFfi)],
        catalog.CanManageEmotes,
        catalog.CanComposeDiscovery);

    public static Ffi.EmoteAction ToFfi(EmoteAction action) => action switch
    {
        EmoteAction.Add => Ffi.EmoteAction.Add,
        EmoteAction.Remove => Ffi.EmoteAction.Remove,
        _ => Ffi.EmoteAction.Add,
    };

    public static EmoteChange FromFfi(Ffi.EmoteChange change) => new(change.EmoteId, change.Ok, change.Message);

    public static Ffi.EmoteChange ToFfi(EmoteChange change) => new(change.EmoteId, change.Succeeded, change.Message);

    public static VoiceSettings FromFfi(Ffi.VoiceSettings settings) => new()
    {
        ChannelId = settings.ChannelId,
        IsStatusEnabled = settings.StatusEnabled,
        Status = settings.StatusEmoji,
    };

    public static Ffi.VoiceSettings ToFfi(VoiceSettings settings) => new(
        settings.ChannelId,
        settings.IsStatusEnabled,
        settings.Status);

    public static VoiceOptions FromFfi(Ffi.VoiceSettingsResponse response) => new()
    {
        Settings = FromFfi(response.Voice),
        Channels = [.. response.Channels.Select(static channel => new VoiceChannel(channel.Id, channel.Name))],
    };

    public static EmotePolicyOptions FromFfi(Ffi.EmoteSettingsResponse response) => new(
        new EmotePolicy
        {
            SevenTvSet = response.SevenTvSet,
            AllowsEveryone = response.AllowEveryone,
            AllowedRoleIds = response.AllowedRoles,
        },
        [.. response.Roles.Select(static role => new GuildRole(role.Id, role.Name))]);

    public static CatalogHistory FromFfi(Ffi.CatalogHistoryResponse response) => new(
        response.CurrentRevision,
        [.. response.Revisions.Select(static revision => new CatalogRevisionEntry(
            revision.Revision,
            revision.RecordedAt,
            revision.ActorId,
            revision.Edit switch
            {
                Ffi.CatalogEdit.Baseline => new CatalogEdit("baseline", null, null),
                Ffi.CatalogEdit.Added added => new CatalogEdit("added", null, added.Name),
                Ffi.CatalogEdit.Removed removed => new CatalogEdit("removed", null, removed.Name),
                Ffi.CatalogEdit.Settings => new CatalogEdit("settings", null, null),
                Ffi.CatalogEdit.Restored restored => new CatalogEdit("restored", restored.Revision, null),
                Ffi.CatalogEdit.Unknown => new CatalogEdit("unknown", null, null),
                _ => new CatalogEdit("unknown", null, null),
            }))]);

    public static CatalogPreview FromFfi(Ffi.CatalogPreview preview) => new()
    {
        CurrentRevision = preview.CurrentRevision,
        TargetRevision = preview.TargetRevision,
        Added = preview.Added,
        Removed = preview.Removed,
        Updated = preview.Updated,
        OrderChanged = preview.OrderChanged,
        CurrentSettings = new EmotePolicy
        {
            SevenTvSet = preview.CurrentSettings.SevenTvSet,
            AllowsEveryone = preview.CurrentSettings.AllowEveryone,
            AllowedRoleIds = preview.CurrentSettings.AllowedRoles,
        },
        RestoredSettings = new EmotePolicy
        {
            SevenTvSet = preview.RestoredSettings.SevenTvSet,
            AllowsEveryone = preview.RestoredSettings.AllowEveryone,
            AllowedRoleIds = preview.RestoredSettings.AllowedRoles,
        },
    };

    public static GameTicket FromFfi(Ffi.GameTicket ticket) => new(ticket.Ticket, ticket.UserId);

    public static GamePhase FromFfi(Ffi.GamePhase phase) => phase switch
    {
        Ffi.GamePhase.Lobby => GamePhase.Lobby,
        Ffi.GamePhase.Loading => GamePhase.Loading,
        Ffi.GamePhase.Ready => GamePhase.Ready,
        Ffi.GamePhase.Round => GamePhase.Round,
        Ffi.GamePhase.Reveal => GamePhase.Reveal,
        Ffi.GamePhase.Final => GamePhase.Final,
        _ => GamePhase.Lobby,
    };

    public static Ffi.GamePhase ToFfi(GamePhase phase) => phase switch
    {
        GamePhase.Lobby => Ffi.GamePhase.Lobby,
        GamePhase.Loading => Ffi.GamePhase.Loading,
        GamePhase.Ready => Ffi.GamePhase.Ready,
        GamePhase.Round => Ffi.GamePhase.Round,
        GamePhase.Reveal => Ffi.GamePhase.Reveal,
        GamePhase.Final => Ffi.GamePhase.Final,
        _ => Ffi.GamePhase.Lobby,
    };

    public static GameState FromFfi(Ffi.GameSnapshot snapshot) => new()
    {
        Phase = FromFfi(snapshot.Phase),
        Round = checked((int)snapshot.Round),
        Rounds = checked((int)snapshot.Rounds),
        RoundMilliseconds = checked((int)snapshot.RoundMs),
        Image = snapshot.Image,
        RemainingMilliseconds = snapshot.RemainingMs is { } ms ? (int)Math.Min(ms, int.MaxValue) : null,
        Hint = snapshot.Hint,
        Answer = snapshot.Answer,
        Winner = snapshot.Winner,
        Points = snapshot.Points is { } pts ? (int)Math.Min(pts, int.MaxValue) : null,
        Players = [.. snapshot.Players.Select(static player => new GameScore(player.Id, checked((int)player.Score)))],
        Guesses = [.. snapshot.Guesses.Select(static guess => new GameGuess(guess.Id, guess.Text))],
        Notice = snapshot.Notice,
    };

    public static Ffi.GameSnapshot ToFfi(GameState state) => new(
        ToFfi(state.Phase),
        (ulong)Math.Max(0, state.Round),
        (ulong)Math.Max(0, state.Rounds),
        (ulong)Math.Max(0, state.RoundMilliseconds),
        state.Image,
        state.RemainingMilliseconds is { } rem ? (ulong)Math.Max(0, rem) : null,
        state.Hint,
        state.Answer,
        state.Winner,
        state.Points is { } pts ? (ulong)Math.Max(0, pts) : null,
        [.. state.Players.Select(static player => new Ffi.GameScore(player.Id, (ulong)Math.Max(0, player.Score)))],
        [.. state.Guesses.Select(static guess => new Ffi.SharedGuess(guess.Id, guess.Text))],
        state.Notice);

    public static Ffi.GameMessage ToFfi(GameMessage message) => message switch
    {
        GameMessage.RoomState state => new Ffi.GameMessage.State(ToFfi(state.Value)),
        GameMessage.WrongGuess => new Ffi.GameMessage.Wrong(),
        GameMessage.RoomError error => new Ffi.GameMessage.Error(error.Reason),
        _ => throw new ArgumentOutOfRangeException(nameof(message)),
    };

    public static GameMessage FromFfi(Ffi.GameMessage message) => message switch
    {
        Ffi.GameMessage.State state => new GameMessage.RoomState(FromFfi(state.StateValue)),
        Ffi.GameMessage.Wrong => new GameMessage.WrongGuess(),
        Ffi.GameMessage.Error error => new GameMessage.RoomError(error.Message),
        _ => throw new ArgumentOutOfRangeException(nameof(message)),
    };

    public static Ffi.DiscoveryMode ToFfi(DiscoveryMode mode) => mode switch
    {
        DiscoveryMode.Trending => Ffi.DiscoveryMode.Trending,
        DiscoveryMode.Top => Ffi.DiscoveryMode.Top,
        _ => Ffi.DiscoveryMode.Trending,
    };

    public static Ffi.EmoteFilter ToFfi(EmoteFilter filter) => new(
        filter.Query,
        filter.Tags,
        filter.Motion switch
        {
            MotionFilter.Any => Ffi.MotionFilter.Any,
            MotionFilter.Animated => Ffi.MotionFilter.Animated,
            MotionFilter.Still => Ffi.MotionFilter.Static,
            _ => Ffi.MotionFilter.Any,
        },
        filter.Overlay switch
        {
            OverlayFilter.Any => Ffi.OverlayFilter.Any,
            OverlayFilter.Overlaying => Ffi.OverlayFilter.Overlaying,
            OverlayFilter.Regular => Ffi.OverlayFilter.Regular,
            _ => Ffi.OverlayFilter.Any,
        },
        filter.ShowsOnlyAdded,
        IncludeSyntheticTags: true,
        MaxTagTerms: EmoteFilter.MaxTagTerms);

    public static DiscoveryPage FromFfi(Ffi.DiscoveryPage page) => new(
        [.. page.Emotes.Select(static emote => FromFfi(Ffi.BotgeClientUniffiMethods.DiscoveryEmoteToCatalog(emote)))],
        checked((int)page.PageCount));

    public static Ffi.OAuthTokens ToFfi(OAuthTokens tokens) => new(
        tokens.AccessToken,
        tokens.RefreshToken,
        (ulong)Math.Max(0L, tokens.ExpiresAt.ToUnixTimeSeconds()),
        tokens.Scope);

    public static OAuthTokens FromFfi(Ffi.OAuthTokens tokens) => new(
        tokens.AccessToken,
        tokens.RefreshToken,
        DateTimeOffset.FromUnixTimeSeconds(
            tokens.ExpiresAt > long.MaxValue ? long.MaxValue : (long)tokens.ExpiresAt),
        tokens.Scope);
}
