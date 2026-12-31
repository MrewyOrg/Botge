using System.Security.Cryptography;
using System.Text.Json;
using System.Text.Json.Serialization;
using Ffi = uniffi.botge_client_uniffi;

namespace Botge.Api;

/// <summary>A Guess room that app players share by code.</summary>
public sealed class GameRoomCode
{
    /// <summary>Characters in a generated code.</summary>
    public const int Length = 6;

    private GameRoomCode(string code, string instanceId)
    {
        Code = code;
        InstanceId = instanceId;
    }

    /// <summary>The code people type and share.</summary>
    public string Code { get; }

    /// <summary>The room's instance ID on the server.</summary>
    public string InstanceId { get; }

    /// <summary>Parses a typed or shared code.</summary>
    /// <param name="text">The code, optionally with the app- prefix.</param>
    /// <returns>The code, or <see langword="null"/> when it is empty or too long.</returns>
    public static GameRoomCode? Parse(string text) =>
        Ffi.BotgeClientUniffiMethods.ParseGameRoomCode(text) is { } parsed
            ? new GameRoomCode(parsed.Code, parsed.InstanceId)
            : null;

    /// <summary>Creates a random room code.</summary>
    /// <returns>A code of <see cref="Length"/> characters.</returns>
    public static GameRoomCode Random()
    {
        var info = Ffi.BotgeClientUniffiMethods.RoomCodeFromRandomBytes(RandomNumberGenerator.GetBytes(Length));
        return new GameRoomCode(info.Code, info.InstanceId);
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
    public bool IsPlaying =>
        Ffi.BotgeClientUniffiMethods.GameSnapshotIsPlaying(CoreBridge.ToFfi(this));

    /// <summary>How the match ended, once it is final.</summary>
    public MatchResult? Result =>
        Ffi.BotgeClientUniffiMethods.GameSnapshotMatchResult(CoreBridge.ToFfi(this)) switch
        {
            Ffi.MatchResult.NobodyScored => new MatchResult.NobodyScored(),
            Ffi.MatchResult.Tie => new MatchResult.Tie(),
            Ffi.MatchResult.Won won => new MatchResult.Won(won.PlayerId),
            _ => null,
        };

    /// <summary>The blur radius for a round with time left.</summary>
    /// <param name="remaining">Seconds left.</param>
    /// <param name="length">The round length in seconds.</param>
    /// <returns>The blur radius.</returns>
    public static double Blur(double remaining, double length) =>
        Ffi.BotgeClientUniffiMethods.GameSnapshotBlurRadius(remaining, length);

    /// <summary>The player's place, from 1. Equal scores share a place.</summary>
    /// <param name="playerId">A Discord account ID.</param>
    /// <returns>The place, or <see langword="null"/> when the player has no row.</returns>
    public int? Rank(string playerId) =>
        Ffi.BotgeClientUniffiMethods.GameSnapshotRankOf(CoreBridge.ToFfi(this), playerId) is { } rank
            ? checked((int)rank)
            : null;

    /// <summary>
    /// Cuts a guess to the hint's length while a round is open. The server builds the hint with one slot per
    /// Unicode scalar of the answer, so both are counted in scalars, like every other Botge client.
    /// </summary>
    /// <param name="text">The typed guess.</param>
    /// <returns>The text the field keeps.</returns>
    public string LimitedGuess(string text) =>
        Ffi.BotgeClientUniffiMethods.LimitedGuess(CoreBridge.ToFfi(Phase), Hint, text);

    /// <summary>Formats <paramref name="hint"/> with spaces between its slots, one per Unicode scalar, so letter counts stay readable.</summary>
    /// <param name="hint">The hint string from the room state.</param>
    /// <returns>The spaced hint string, or empty when <paramref name="hint"/> is blank.</returns>
    public static string FormatHintSlots(string? hint) =>
        Ffi.BotgeClientUniffiMethods.FormatHintSlots(hint);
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

            if (typeProperty.GetString() is not ("state" or "wrong" or "error"))
            {
                return null;
            }
        }
        catch (JsonException)
        {
            throw new ApiException(ApiFailure.Malformed);
        }

        try
        {
            return CoreBridge.FromFfi(Ffi.BotgeClientUniffiMethods.ParseGameMessage(json));
        }
        catch (Ffi.BotgeCoreException exception)
        {
            throw CoreBridge.ToApiException(exception);
        }
    }
}

/// <summary>A command the local player sends to a Guess room.</summary>
public static class GameCommand
{
    /// <summary>Longest guess the server checks, in UTF-8 bytes.</summary>
    public const int MaxGuessBytes = 200;

    /// <summary>The JSON that starts a match.</summary>
    /// <returns>The message.</returns>
    public static string Start() =>
        Ffi.BotgeClientUniffiMethods.EncodeGameCommand(new Ffi.GameCommand.Start());

    /// <summary>The JSON for one guess.</summary>
    /// <param name="text">The guess.</param>
    /// <returns>The message.</returns>
    public static string Guess(string text) =>
        Ffi.BotgeClientUniffiMethods.EncodeGameCommand(new Ffi.GameCommand.Guess(text));
}
