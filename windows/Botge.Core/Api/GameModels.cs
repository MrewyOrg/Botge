using System.Security.Cryptography;
using System.Text.Json;
using System.Text.Json.Serialization;

namespace Botge.Api;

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

        return typed.Length is < 1 or > 32 || typed.AsSpan().ContainsAnyExcept(CharSets.AsciiAlphanumeric)
            ? null
            : new GameRoomCode(typed);
    }

    /// <summary>Creates a random room code.</summary>
    /// <returns>A code of <see cref="Length"/> characters.</returns>
    public static GameRoomCode Random() =>
        new(RandomNumberGenerator.GetString(Alphabet, Length));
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
    public MatchResult? Result =>
        Phase != GamePhase.Final
            ? null
            : Players.Count == 0 || Players[0].Score <= 0
                ? new MatchResult.NobodyScored()
                : Players.Count > 1 && Players[1].Score == Players[0].Score
                    ? new MatchResult.Tie()
                    : new MatchResult.Won(Players[0].Id);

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

    /// <summary>
    /// Cuts a guess to the hint's length while a round is open. The server builds the hint with one slot per
    /// Unicode scalar of the answer, so both are counted in scalars, like every other Botge client.
    /// </summary>
    /// <param name="text">The typed guess.</param>
    /// <returns>The text the field keeps.</returns>
    public string LimitedGuess(string text)
    {
        if (Phase != GamePhase.Round || Hint is null)
        {
            return text;
        }

        var slots = Hint.EnumerateRunes().Count();
        var kept = 0;
        var end = 0;
        foreach (var rune in text.EnumerateRunes())
        {
            if (kept == slots)
            {
                return text[..end];
            }

            kept++;
            end += rune.Utf16SequenceLength;
        }

        return text;
    }

    /// <summary>Formats <paramref name="hint"/> with spaces between its slots, one per Unicode scalar, so letter counts stay readable.</summary>
    /// <param name="hint">The hint string from the room state.</param>
    /// <returns>The spaced hint string, or empty when <paramref name="hint"/> is blank.</returns>
    public static string FormatHintSlots(string? hint) =>
        string.IsNullOrWhiteSpace(hint) ? "" : string.Join(' ', hint.EnumerateRunes());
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
            return root.ValueKind != JsonValueKind.Object
                || !root.TryGetProperty("type", out var typeProperty)
                || typeProperty.ValueKind != JsonValueKind.String
                ? throw new ApiException(ApiFailure.Malformed)
                : typeProperty.GetString() switch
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
        return state.Round < 0 || state.Rounds < 0 || state.RoundMilliseconds < 0
            ? throw new ApiException(ApiFailure.Malformed)
            : state with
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
        JsonSerializer.Serialize(new GuessPayload("guess", text), BotgeJson.Options);

    private sealed record GuessPayload(string Type, string Text);
}
