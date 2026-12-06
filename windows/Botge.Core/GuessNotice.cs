namespace Botge;

/// <summary>The Guess text shown in a Windows toast. The toast can appear on the lock screen.</summary>
public static class GuessNotice
{
    /// <summary>The toast body for a playing match, or <see langword="null"/> when the match is idle.</summary>
    /// <param name="state">The latest room state.</param>
    /// <param name="playerId">The signed-in player's Discord account ID.</param>
    /// <param name="isPrivate">Whether App Lock is on. The place is then left out.</param>
    /// <returns>The body text.</returns>
    public static string? Text(GameState state, string playerId, bool isPrivate)
    {
        if (!state.IsPlaying || state.Phase == GamePhase.Loading)
        {
            return null;
        }

        var summary = string.IsNullOrWhiteSpace(state.Hint)
            ? $"{state.Phase} {state.Round}/{state.Rounds}"
            : $"{state.Phase} {state.Round}/{state.Rounds} {state.Hint}";
        if (isPrivate || state.Rank(playerId) is not int rank)
        {
            return summary;
        }

        return $"{summary}  #{rank}";
    }
}
