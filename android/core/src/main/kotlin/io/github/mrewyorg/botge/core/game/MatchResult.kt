package io.github.mrewyorg.botge.core.game

/** How a finished match ended. */
public sealed interface MatchResult {
    /** Nobody scored a point. */
    public data object NobodyScored : MatchResult

    /** Two or more players share the highest score. */
    public data object Tie : MatchResult

    /**
     * One player has the highest score.
     *
     * @property player The winner's Discord account ID.
     */
    public data class Won(
        val player: String,
    ) : MatchResult
}
