using System.Text.Json;
using System.Text.Json.Serialization;

namespace Botge.Api;

/// <summary>JSON options used by the app API.</summary>
public static class BotgeJson
{
    /// <summary>Camel-case JSON that omits nulls.</summary>
    public static JsonSerializerOptions Options { get; } = new(JsonSerializerDefaults.Web)
    {
        DefaultIgnoreCondition = JsonIgnoreCondition.WhenWritingNull,
        Converters = { new JsonStringEnumConverter(JsonNamingPolicy.CamelCase) },
    };
}

/// <summary>A server the signed-in user shares with Botge.</summary>
/// <param name="Id">The Discord server ID.</param>
/// <param name="Name">The server name.</param>
/// <param name="Icon">The icon URL, when the server has one.</param>
/// <param name="IsAdministrator">Whether the user administers the server.</param>
public sealed record SharedGuild(
    string Id,
    string Name,
    [property: JsonPropertyName("icon")] Uri? Icon,
    [property: JsonPropertyName("administrator")] bool IsAdministrator)
{
    /// <summary>The Discord CDN icon URL when valid HTTPS, or <see langword="null"/> otherwise.</summary>
    public Uri? SafeIconUrl => Icon is { IsAbsoluteUri: true, Scheme: "https", Host: "cdn.discordapp.com" }
        ? Icon
        : null;
}

internal sealed record GuildList(
    [property: JsonPropertyName("guilds")] IReadOnlyList<SharedGuild> Guilds);

internal sealed record GuildBody([property: JsonPropertyName("guildId")] string GuildId);

internal sealed record EmoteBody(
    [property: JsonPropertyName("guildId")] string GuildId,
    [property: JsonPropertyName("emoteId")] string EmoteId);

internal sealed record BatchBody(
    [property: JsonPropertyName("guildId")] string GuildId,
    [property: JsonPropertyName("action")] EmoteAction Action,
    [property: JsonPropertyName("emoteIds")] IReadOnlyList<string> EmoteIds);

internal sealed record MessageBody(string Message);

internal sealed record ErrorBody(string? Code, string? Message);

internal sealed record TicketBody(string Ticket);

internal sealed record JoinBody(
    [property: JsonPropertyName("guildId")] string GuildId,
    [property: JsonPropertyName("instanceId")] string InstanceId);

internal sealed record BorderBody(string Color);

internal sealed record BorderSaveBody(
    [property: JsonPropertyName("guildId")] string GuildId,
    string Color);

/// <summary>Whether a batch adds or removes emotes.</summary>
public enum EmoteAction
{
    /// <summary>Add each emote.</summary>
    Add,

    /// <summary>Remove each emote.</summary>
    Remove,
}

/// <summary>The provider that owns an emote.</summary>
public enum EmoteSource
{
    /// <summary>7TV.</summary>
    [JsonStringEnumMemberName("7TV")]
    SevenTv,
}

/// <summary>One emote in a server catalog.</summary>
public sealed record CatalogEmote
{
    /// <summary>The name people type.</summary>
    public required string Name { get; init; }

    /// <summary>The owning provider.</summary>
    public required EmoteSource Source { get; init; }

    /// <summary>The catalog image path.</summary>
    public required string Image { get; init; }

    /// <summary>A larger image path, when the provider publishes one.</summary>
    public string? Preview { get; init; }

    /// <summary>Whether the provider advertises an animation.</summary>
    [JsonPropertyName("animated")]
    public required bool IsAnimated { get; init; }

    /// <summary>Whether the emote draws over the preceding emote.</summary>
    [JsonPropertyName("overlaying")]
    public bool IsOverlay { get; init; }

    /// <summary>Provider search tags.</summary>
    public IReadOnlyList<string> Tags { get; init; } = [];

    /// <summary>Whether the server added this emote individually.</summary>
    [JsonPropertyName("added")]
    public bool IsAdded { get; init; }

    /// <summary>The token used in /emote-compose, when the emote can be composed.</summary>
    public string? ComposeToken { get; init; }

    /// <summary>The 7TV emote ID, for 7TV emotes.</summary>
    [JsonPropertyName("sevenTVId")]
    public string? SevenTvId { get; init; }

    /// <summary>A stable identity within one catalog.</summary>
    public string Key => $"{Source}|{Image}";

    /// <summary>Labels that tag filters match.</summary>
    public IReadOnlyList<string> FilterTags
    {
        get
        {
            var labels = new List<string>
            {
                Source == EmoteSource.SevenTv ? "7TV" : Source.ToString(),
                IsAnimated ? "Animated" : "Static",
                IsOverlay ? "Overlaying" : "Regular",
            };
            if (IsAdded)
            {
                labels.Add("Added");
            }

            foreach (var tag in Tags.Where(tag => !labels.Contains(tag, StringComparer.Ordinal)))
            {
                labels.Add(tag);
            }

            return labels;
        }
    }
}

/// <summary>A server catalog and what the member may do with it.</summary>
/// <param name="Emotes">Every emote, in catalog order.</param>
/// <param name="CanManageEmotes">Whether the member may add and remove emotes.</param>
/// <param name="CanComposeDiscovery">Whether unadded 7TV emotes can be composed.</param>
public sealed record Catalog(
    IReadOnlyList<CatalogEmote> Emotes,
    bool CanManageEmotes,
    bool CanComposeDiscovery)
{
    /// <summary>Applies the server's added state and compose token to a discovered emote.</summary>
    /// <param name="discovered">An entry from 7TV discovery.</param>
    /// <returns>The entry with the server's state applied.</returns>
    public CatalogEmote Resolve(CatalogEmote discovered)
    {
        if (discovered.SevenTvId is not { } id)
        {
            return discovered;
        }

        CatalogEmote? known = null;
        foreach (var emote in Emotes)
        {
            if (emote.SevenTvId == id)
            {
                known = emote;
                break;
            }
        }

        return ApplyKnown(discovered, id, known);
    }

    /// <summary>Applies the server's state to many discovered emotes, indexing the catalog once.</summary>
    /// <param name="discovered">Entries from 7TV discovery.</param>
    /// <returns>The entries in the same order with server state applied.</returns>
    public IReadOnlyList<CatalogEmote> Resolve(IReadOnlyList<CatalogEmote> discovered)
    {
        var index = new Dictionary<string, CatalogEmote>(StringComparer.Ordinal);
        foreach (var entry in Emotes.SelectMany(static emote => emote.SevenTvId is { } id
            ? [new KeyValuePair<string, CatalogEmote>(id, emote)]
            : Array.Empty<KeyValuePair<string, CatalogEmote>>()))
        {
            index.TryAdd(entry.Key, entry.Value);
        }

        var resolved = new CatalogEmote[discovered.Count];
        for (var i = 0; i < discovered.Count; i++)
        {
            var entry = discovered[i];
            if (entry.SevenTvId is not { } id)
            {
                resolved[i] = entry;
                continue;
            }

            index.TryGetValue(id, out var known);
            resolved[i] = ApplyKnown(entry, id, known);
        }

        return resolved;
    }

    private CatalogEmote ApplyKnown(CatalogEmote discovered, string sevenTvId, CatalogEmote? known)
    {
        var token = known?.ComposeToken ?? (CanComposeDiscovery ? $"7tv:{sevenTvId}" : null);
        return discovered with
        {
            IsAdded = known?.IsAdded ?? false,
            ComposeToken = token,
        };
    }
}

/// <summary>The outcome of one item in a batch emote change.</summary>
/// <param name="EmoteId">The 7TV emote ID.</param>
/// <param name="Succeeded">Whether the change was saved.</param>
/// <param name="Message">What happened.</param>
public sealed record EmoteChange(
    [property: JsonPropertyName("emoteId")] string EmoteId,
    [property: JsonPropertyName("ok")] bool Succeeded,
    string Message);

/// <summary>Narrows a catalog by animation.</summary>
public enum MotionFilter
{
    /// <summary>Every emote.</summary>
    Any,

    /// <summary>Only animated emotes.</summary>
    Animated,

    /// <summary>Only still emotes.</summary>
    Still,
}

/// <summary>Narrows a catalog by overlay.</summary>
public enum OverlayFilter
{
    /// <summary>Every emote.</summary>
    Any,

    /// <summary>Only overlay emotes.</summary>
    Overlaying,

    /// <summary>Only regular emotes.</summary>
    Regular,
}

/// <summary>Search and filter settings for a catalog.</summary>
public sealed class EmoteFilter
{
    /// <summary>Most tag terms one filter uses.</summary>
    public const int MaxTagTerms = 12;

    /// <summary>Text the emote name must contain, ignoring case.</summary>
    public string Query { get; set; } = "";

    /// <summary>Animated, still, or both.</summary>
    public MotionFilter Motion { get; set; } = MotionFilter.Any;

    /// <summary>Overlay, regular, or both.</summary>
    public OverlayFilter Overlay { get; set; } = OverlayFilter.Any;

    /// <summary>Show only emotes the server added individually.</summary>
    public bool ShowsOnlyAdded { get; set; }

    /// <summary>Comma-separated tag terms.</summary>
    public string Tags { get; set; } = "";

    /// <summary>How many filters besides the search text are active.</summary>
    public int ActiveCount =>
        (Motion != MotionFilter.Any ? 1 : 0)
        + (Overlay != OverlayFilter.Any ? 1 : 0)
        + (ShowsOnlyAdded ? 1 : 0)
        + (TagTerms.Count > 0 ? 1 : 0);

    /// <summary>The lowercased tag terms, at most <see cref="MaxTagTerms"/>.</summary>
    public IReadOnlyList<string> TagTerms =>
        Tags.Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries)
            .Select(static term => System.Globalization.CultureInfo.InvariantCulture.TextInfo.ToLower(term))
            .Take(MaxTagTerms)
            .ToArray();

    /// <summary>Whether <paramref name="emote"/> passes every active filter.</summary>
    /// <param name="emote">A catalog emote.</param>
    /// <returns><see langword="true"/> when it should be shown.</returns>
    public bool Matches(CatalogEmote emote)
    {
        var search = Query.Trim();
        if (search.Length > 0 && !emote.Name.Contains(search, StringComparison.OrdinalIgnoreCase))
        {
            return false;
        }

        if (Motion != MotionFilter.Any && emote.IsAnimated != (Motion == MotionFilter.Animated))
        {
            return false;
        }

        if (Overlay != OverlayFilter.Any && emote.IsOverlay != (Overlay == OverlayFilter.Overlaying))
        {
            return false;
        }

        if (ShowsOnlyAdded && !emote.IsAdded)
        {
            return false;
        }

        if (TagTerms.Count == 0)
        {
            return true;
        }

        var labels = emote.FilterTags;
        return TagTerms.All(term => labels.Any(label => label.Contains(term, StringComparison.OrdinalIgnoreCase)));
    }
}

/// <summary>Saved voice settings.</summary>
public sealed record VoiceSettings
{
    /// <summary>Most UTF-8 bytes the status text may use.</summary>
    public const int MaxStatusBytes = 128;

    /// <summary>The voice channel Botge stays in, or <see langword="null"/> to stay disconnected.</summary>
    [JsonPropertyName("channelId")]
    public string? ChannelId { get; init; }

    /// <summary>Whether Botge sets the status text.</summary>
    [JsonPropertyName("statusEnabled")]
    public bool IsStatusEnabled { get; init; }

    /// <summary>The status text, kept while the status is off.</summary>
    [JsonPropertyName("statusEmoji")]
    public string? Status { get; init; }

    /// <summary>The settings with blank status text removed.</summary>
    /// <returns>The normalized settings.</returns>
    public VoiceSettings Normalized()
    {
        var text = Status?.Trim() ?? "";
        var channel = ChannelId?.Trim() ?? "";
        return this with
        {
            ChannelId = channel.Length == 0 ? null : channel,
            Status = text.Length == 0 ? null : text,
        };
    }

    /// <summary>Whether the status text is short enough and has no control characters.</summary>
    public bool IsStatusValid
    {
        get
        {
            var text = Normalized().Status;
            return text is null
                || (EncodingUtf8Length(text) <= MaxStatusBytes && text.All(static character => !char.IsControl(character)));
        }
    }

    private static int EncodingUtf8Length(string text) => System.Text.Encoding.UTF8.GetByteCount(text);
}

/// <summary>A voice channel Botge can join.</summary>
/// <param name="Id">The Discord channel ID.</param>
/// <param name="Name">The channel name.</param>
public sealed record VoiceChannel(string Id, string Name);

/// <summary>Saved voice settings and the channels Botge can join.</summary>
public sealed record VoiceOptions
{
    /// <summary>The saved preference.</summary>
    [JsonPropertyName("voice")]
    public required VoiceSettings Settings { get; init; }

    /// <summary>Channels Botge can join.</summary>
    public required IReadOnlyList<VoiceChannel> Channels { get; init; }

    /// <summary>The picker entries, including a saved channel the server no longer lists.</summary>
    public IReadOnlyList<VoiceChannel> Choices =>
        Settings.ChannelId is { } saved && Channels.All(channel => channel.Id != saved)
            ? [.. Channels, new VoiceChannel(saved, "Unavailable Channel")]
            : Channels;
}

internal sealed record VoiceBody(
    [property: JsonPropertyName("guildId")] string GuildId,
    VoiceSettings Voice);

/// <summary>Who may manage individual 7TV additions, and which set feeds the catalog.</summary>
public sealed record EmotePolicy
{
    /// <summary>Most roles the policy may allow.</summary>
    public const int MaxRoles = 25;

    /// <summary>The 7TV emote set ID.</summary>
    [JsonPropertyName("sevenTvSet")]
    public string? SevenTvSet { get; init; }

    /// <summary>Whether every member may manage emotes.</summary>
    [JsonPropertyName("allowEveryone")]
    public bool AllowsEveryone { get; init; }

    /// <summary>Roles whose members may manage emotes.</summary>
    [JsonPropertyName("allowedRoles")]
    public IReadOnlyList<string> AllowedRoleIds { get; init; } = [];

    /// <summary>The policy with a blank set ID removed.</summary>
    /// <returns>The normalized policy.</returns>
    public EmotePolicy Normalized()
    {
        var set = SevenTvSet?.Trim() ?? "";
        return this with { SevenTvSet = set.Length == 0 ? null : set };
    }

    /// <summary>Whether the set is empty or a valid 7TV ID, and the role list is within the limit.</summary>
    public bool IsValid =>
        (Normalized().SevenTvSet is not { } set || SevenTvId.IsValid(set))
        && AllowedRoleIds.Count <= MaxRoles;
}

/// <summary>A server role that can be allowed to manage emotes.</summary>
/// <param name="Id">The Discord role ID.</param>
/// <param name="Name">The role name.</param>
public sealed record GuildRole(string Id, string Name);

/// <summary>A saved emote policy and the roles the picker can offer.</summary>
[JsonConverter(typeof(EmotePolicyOptionsConverter))]
public sealed class EmotePolicyOptions
{
    /// <summary>Creates policy options.</summary>
    /// <param name="policy">The saved policy.</param>
    /// <param name="roles">The server's roles.</param>
    public EmotePolicyOptions(EmotePolicy policy, IReadOnlyList<GuildRole> roles)
    {
        Policy = policy;
        Roles = roles;
    }

    /// <summary>The saved policy.</summary>
    public EmotePolicy Policy { get; }

    /// <summary>Roles the administrator can allow.</summary>
    public IReadOnlyList<GuildRole> Roles { get; }

    /// <summary>The picker entries, including saved roles the server no longer lists.</summary>
    public IReadOnlyList<GuildRole> Choices
    {
        get
        {
            var known = Roles.Select(static role => role.Id).ToHashSet(StringComparer.Ordinal);
            var missing = Policy.AllowedRoleIds
                .Where(id => !known.Contains(id))
                .Select(id => new GuildRole(id, "Unavailable Role"));
            return [.. Roles, .. missing];
        }
    }
}

internal sealed record EmotePolicyBody(
    [property: JsonPropertyName("guildId")] string GuildId,
    EmotePolicy Emotes);

/// <summary>A personal emote border color stored as six hexadecimal digits.</summary>
public sealed class BorderColor
{
    private BorderColor(int rgb) => Rgb = rgb;

    /// <summary>Plain white, the border offered before the user picks one.</summary>
    public static BorderColor White { get; } = new(0xFFFFFF);

    /// <summary>The 24-bit RGB value.</summary>
    public int Rgb { get; }

    /// <summary>Six uppercase hexadecimal digits.</summary>
    public string Hex => Rgb.ToString("X6", System.Globalization.CultureInfo.InvariantCulture);

    /// <summary>Parses six hexadecimal digits, with or without a leading #.</summary>
    /// <param name="hex">The color text.</param>
    /// <returns>The color, or <see langword="null"/> when the text is not six hex digits.</returns>
    public static BorderColor? Parse(string hex)
    {
        var text = hex.StartsWith('#') ? hex[1..] : hex;
        if (text.Length != 6 || !text.All(Uri.IsHexDigit))
        {
            return null;
        }

        return new BorderColor(Convert.ToInt32(text, 16));
    }
}

/// <summary>A Guess room that app players share by code.</summary>
public sealed class GameRoomCode
{
    /// <summary>Characters in a generated code.</summary>
    public const int Length = 6;

    private const string Alphabet = "23456789ABCDEFGHJKMNPQRSTUVWXYZ";
    private const string Prefix = "app-";

    private GameRoomCode(string code) => Code = code;

    /// <summary>The code people type and share.</summary>
    public string Code { get; }

    /// <summary>The room's instance ID on the server.</summary>
    public string InstanceId => Prefix + Code;

    /// <summary>Parses a typed or shared code.</summary>
    /// <param name="text">The code, optionally with the app- prefix.</param>
    /// <returns>The code, or <see langword="null"/> when it is empty or too long.</returns>
    public static GameRoomCode? Parse(string text)
    {
        var typed = text.Trim().ToUpperInvariant();
        if (typed.StartsWith(Prefix, StringComparison.OrdinalIgnoreCase))
        {
            typed = typed[Prefix.Length..];
        }

        if (typed.Length is < 1 or > 32 || !typed.All(static character => char.IsAsciiLetterOrDigit(character)))
        {
            return null;
        }

        return new GameRoomCode(typed);
    }

    /// <summary>Creates a random room code.</summary>
    /// <returns>A code of <see cref="Length"/> characters.</returns>
    public static GameRoomCode Random()
    {
        Span<char> letters = stackalloc char[Length];
        for (var index = 0; index < Length; index++)
        {
            letters[index] = Alphabet[System.Security.Cryptography.RandomNumberGenerator.GetInt32(Alphabet.Length)];
        }

        return new GameRoomCode(new string(letters));
    }
}

/// <summary>A one-use ticket for a Guess room.</summary>
/// <param name="Ticket">Presented in the connection's first message.</param>
/// <param name="UserId">The signed-in user's Discord account ID.</param>
public sealed record GameTicket(string Ticket, [property: JsonPropertyName("userId")] string UserId);

/// <summary>Where a Guess room is in its match.</summary>
public enum GamePhase
{
    /// <summary>Waiting for someone to start.</summary>
    Lobby,

    /// <summary>Botge is picking emotes.</summary>
    Loading,

    /// <summary>A short pause before a round.</summary>
    Ready,

    /// <summary>Players are guessing.</summary>
    Round,

    /// <summary>The answer is shown.</summary>
    Reveal,

    /// <summary>The match is over.</summary>
    Final,
}

/// <summary>One player's scoreboard row.</summary>
/// <param name="Id">The Discord account ID.</param>
/// <param name="Score">Points in the current or last match.</param>
public sealed record GameScore(string Id, int Score);

/// <summary>A wrong guess shown to the room.</summary>
/// <param name="Id">The guessing player's Discord account ID.</param>
/// <param name="Text">The guess.</param>
public sealed record GameGuess(string Id, string Text);

/// <summary>How a finished match ended.</summary>
public abstract record MatchResult
{
    private MatchResult()
    {
    }

    /// <summary>Nobody scored.</summary>
    public sealed record NobodyScored : MatchResult;

    /// <summary>Two or more players share the highest score.</summary>
    public sealed record Tie : MatchResult;

    /// <summary>One player has the highest score.</summary>
    /// <param name="PlayerId">The winner's Discord account ID.</param>
    public sealed record Won(string PlayerId) : MatchResult;
}

/// <summary>A Guess room as every player sees it.</summary>
public sealed record GameState
{
    /// <summary>Blur radius when a round starts.</summary>
    public const double StartBlur = 28;

    /// <summary>Blur radius when a round's time runs out.</summary>
    public const double EndBlur = 3;

    /// <summary>Where the match is.</summary>
    public required GamePhase Phase { get; init; }

    /// <summary>The current round, from 1.</summary>
    public int Round { get; init; }

    /// <summary>Rounds in this match.</summary>
    public int Rounds { get; init; }

    /// <summary>The round image token.</summary>
    public string? Image { get; init; }

    /// <summary>Milliseconds left in the phase when the server sent the state.</summary>
    [JsonPropertyName("remainingMs")]
    public int? RemainingMilliseconds { get; init; }

    /// <summary>The full length of a round in milliseconds.</summary>
    [JsonPropertyName("roundMs")]
    public int RoundMilliseconds { get; init; }

    /// <summary>The emote name with hidden letters as underscores.</summary>
    public string? Hint { get; init; }

    /// <summary>The emote's name, during the reveal.</summary>
    public string? Answer { get; init; }

    /// <summary>The player who named the emote.</summary>
    public string? Winner { get; init; }

    /// <summary>Points the winner earned this round.</summary>
    public int? Points { get; init; }

    /// <summary>Players by score, highest first.</summary>
    public IReadOnlyList<GameScore> Players { get; init; } = [];

    /// <summary>The round's most recent wrong guesses.</summary>
    public IReadOnlyList<GameGuess> Guesses { get; init; } = [];

    /// <summary>Why the last match could not start.</summary>
    public string? Notice { get; init; }

    /// <summary>Whether a match is running.</summary>
    public bool IsPlaying => Phase is GamePhase.Loading or GamePhase.Ready or GamePhase.Reveal or GamePhase.Round;

    /// <summary>How the match ended, once it is final.</summary>
    public MatchResult? Result
    {
        get
        {
            if (Phase != GamePhase.Final)
            {
                return null;
            }

            if (Players.Count == 0 || Players[0].Score <= 0)
            {
                return new MatchResult.NobodyScored();
            }

            if (Players.Count > 1 && Players[1].Score == Players[0].Score)
            {
                return new MatchResult.Tie();
            }

            return new MatchResult.Won(Players[0].Id);
        }
    }

    /// <summary>The blur radius for a round with time left.</summary>
    /// <param name="remaining">Seconds left.</param>
    /// <param name="length">The round length in seconds.</param>
    /// <returns>The blur radius.</returns>
    public static double Blur(double remaining, double length)
    {
        var left = length <= 0 ? 0 : Math.Clamp(remaining / length, 0, 1);
        return EndBlur + ((StartBlur - EndBlur) * left);
    }

    /// <summary>The player's place, from 1. Equal scores share a place.</summary>
    /// <param name="playerId">A Discord account ID.</param>
    /// <returns>The place, or <see langword="null"/> when the player has no row.</returns>
    public int? Rank(string playerId)
    {
        var score = Players.FirstOrDefault(player => player.Id == playerId)?.Score;
        return score is null ? null : Players.Count(player => player.Score > score) + 1;
    }

    /// <summary>Cuts a guess to the hint's length while a round is open.</summary>
    /// <param name="text">The typed guess.</param>
    /// <returns>The text the field keeps.</returns>
    public string LimitedGuess(string text) =>
        Phase == GamePhase.Round && Hint is not null && text.Length > Hint.Length ? text[..Hint.Length] : text;

    /// <summary>Formats <paramref name="hint"/> with spaces between character slots so letter counts stay readable.</summary>
    /// <param name="hint">The hint string from the room state.</param>
    /// <returns>The spaced hint string, or empty when <paramref name="hint"/> is blank.</returns>
    public static string FormatHintSlots(string? hint) =>
        string.IsNullOrWhiteSpace(hint) ? "" : string.Join<char>(' ', hint);
}

/// <summary>A message from a Guess room.</summary>
public abstract record GameMessage
{
    private GameMessage()
    {
    }

    /// <summary>The room changed.</summary>
    /// <param name="Value">The new state.</param>
    public sealed record RoomState(GameState Value) : GameMessage;

    /// <summary>The local player's last guess was wrong.</summary>
    public sealed record WrongGuess : GameMessage;

    /// <summary>The room refused the connection.</summary>
    /// <param name="Reason">Why.</param>
    public sealed record RoomError(string Reason) : GameMessage;

    /// <summary>Decodes one room message.</summary>
    /// <param name="json">The message text.</param>
    /// <returns>The message, or <see langword="null"/> when the message type is unknown.</returns>
    /// <exception cref="ApiException">The body is malformed.</exception>
    public static GameMessage? Parse(string json)
    {
        try
        {
            using var document = JsonDocument.Parse(json);
            var root = document.RootElement;
            if (root.ValueKind != JsonValueKind.Object
                || !root.TryGetProperty("type", out var typeProperty)
                || typeProperty.ValueKind != JsonValueKind.String)
            {
                throw new ApiException(ApiFailure.Malformed);
            }

            return typeProperty.GetString() switch
            {
                "state" => root.TryGetProperty("state", out var stateElement)
                    ? new RoomState(ReadState(stateElement))
                    : throw new ApiException(ApiFailure.Malformed),
                "wrong" => new WrongGuess(),
                "error" => root.TryGetProperty("message", out var messageElement)
                    && messageElement.ValueKind == JsonValueKind.String
                    ? new RoomError(messageElement.GetString() ?? "")
                    : throw new ApiException(ApiFailure.Malformed),
                _ => null,
            };
        }
        catch (ApiException)
        {
            throw;
        }
        catch (JsonException)
        {
            throw new ApiException(ApiFailure.Malformed);
        }
    }

    private static GameState ReadState(JsonElement element)
    {
        var state = element.Deserialize<GameState>(BotgeJson.Options) ?? throw new ApiException(ApiFailure.Malformed);
        if (state.Round < 0 || state.Rounds < 0 || state.RoundMilliseconds < 0)
        {
            throw new ApiException(ApiFailure.Malformed);
        }

        return state with
        {
            RemainingMilliseconds = state.RemainingMilliseconds is { } remaining ? Math.Max(remaining, 0) : null,
        };
    }
}

/// <summary>A command the local player sends to a Guess room.</summary>
public static class GameCommand
{
    /// <summary>Longest guess the server checks, in UTF-8 bytes.</summary>
    public const int MaxGuessBytes = 200;

    /// <summary>The JSON that starts a match.</summary>
    /// <returns>The message.</returns>
    public static string Start() => """{"type":"start"}""";

    /// <summary>The JSON for one guess.</summary>
    /// <param name="text">The guess.</param>
    /// <returns>The message.</returns>
    public static string Guess(string text) =>
        JsonSerializer.Serialize(new Dictionary<string, string> { ["type"] = "guess", ["text"] = text });
}

/// <summary>Checks 7TV emote IDs.</summary>
public static class SevenTvId
{
    /// <summary>Whether <paramref name="id"/> is a 24-digit hex or 26-character alphanumeric ID.</summary>
    /// <param name="id">The candidate ID.</param>
    /// <returns><see langword="true"/> when the ID is accepted.</returns>
    public static bool IsValid(string id)
    {
        if (!id.All(static character => char.IsAsciiLetterOrDigit(character)))
        {
            return false;
        }

        return id.Length switch
        {
            24 => id.All(Uri.IsHexDigit),
            26 => true,
            _ => false,
        };
    }
}

/// <summary>Reads a flattened emote-policy response.</summary>
public sealed class EmotePolicyOptionsConverter : JsonConverter<EmotePolicyOptions>
{
    /// <inheritdoc />
    public override EmotePolicyOptions Read(ref Utf8JsonReader reader, Type typeToConvert, JsonSerializerOptions options)
    {
        using var document = JsonDocument.ParseValue(ref reader);
        var policy = document.RootElement.Deserialize<EmotePolicy>(options) ?? throw new JsonException();
        var roles = document.RootElement.TryGetProperty("roles", out var roleElement)
            ? roleElement.Deserialize<IReadOnlyList<GuildRole>>(options) ?? []
            : [];
        return new EmotePolicyOptions(policy, roles);
    }

    /// <inheritdoc />
    public override void Write(Utf8JsonWriter writer, EmotePolicyOptions value, JsonSerializerOptions options) =>
        throw new NotSupportedException();
}
