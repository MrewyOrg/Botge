package io.github.mrewyorg.botge.core.game

import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable

/**
 * A Guess room as every player sees it, from the room's `state` message.
 *
 * Remaining time counts from the moment the server sent the state, so the app never compares its
 * clock with the server's.
 *
 * @property phase Where the match is.
 * @property round The current round, from 1; 0 before the first round.
 * @property rounds Rounds in this match.
 * @property roundMillis The full length of a round.
 * @property players Players by score, highest first.
 * @property remainingMillis Time until the ready beat, round or reveal ends, when it was sent.
 * @property image The random token of the round image.
 * @property hint The emote name with hidden letters as underscores, while the round is open.
 * @property answer The emote's name, during the reveal.
 * @property winner The player who named the emote, during the reveal.
 * @property points Points the winner earned this round.
 * @property guesses The round's most recent wrong guesses, oldest first.
 * @property notice Why the last match could not start.
 */
@Serializable
public data class GameState(
    val phase: GamePhase,
    val round: Int = 0,
    val rounds: Int = 0,
    @SerialName("roundMs") val roundMillis: Int = 0,
    val players: List<GameScore> = emptyList(),
    @SerialName("remainingMs") val remainingMillis: Int? = null,
    val image: String? = null,
    val hint: String? = null,
    val answer: String? = null,
    val winner: String? = null,
    val points: Int? = null,
    val guesses: List<GameGuess> = emptyList(),
    val notice: String? = null,
)

/** Blur radius when a round starts, matching the Activity. */
public const val START_BLUR: Float = 28f

/** Blur radius when a round's time runs out. */
public const val END_BLUR: Float = 3f

/** Whether the counts are whole numbers the app can show. */
internal val GameState.isValid: Boolean
    get() = round >= 0 && rounds >= 0 && roundMillis >= 0

/** How the match ended, once it is final. */
public val GameState.result: MatchResult?
    get() {
        if (phase != GamePhase.Final) {
            return null
        }
        val first = players.firstOrNull()
        return when {
            first == null || first.score <= 0 -> MatchResult.NobodyScored
            players.getOrNull(1)?.score == first.score -> MatchResult.Tie
            else -> MatchResult.Won(first.id)
        }
    }

/**
 * The player's place in the scoreboard, from 1; players with equal scores share a place.
 *
 * @param player A Discord account ID.
 * @return The place, or `null` when the player has no row.
 */
public fun GameState.rank(player: String): Int? {
    val score = players.firstOrNull { it.id == player }?.score ?: return null
    return players.count { it.score > score } + 1
}

/**
 * [text] cut to the hint's length while a round is open, since a longer guess cannot match;
 * otherwise [text] unchanged.
 *
 * @param text The typed guess.
 * @return The guess the field keeps.
 */
public fun GameState.limitedGuess(text: String): String {
    val length = hint?.let { it.codePointCount(0, it.length) }
    if (phase != GamePhase.Round || length == null ||
        text.codePointCount(0, text.length) <= length
    ) {
        return text
    }
    return text.substring(0, text.offsetByCodePoints(0, length))
}

/**
 * The blur radius for a round image with [remainingMillis] left, easing from [START_BLUR] to
 * [END_BLUR] over the round, as in the Activity.
 *
 * @param remainingMillis Time left in the round.
 * @param roundMillis The round length.
 * @return The blur radius.
 */
public fun roundBlur(
    remainingMillis: Long,
    roundMillis: Long,
): Float {
    val left =
        if (roundMillis <=
            0
        ) {
            0f
        } else {
            (remainingMillis.toFloat() / roundMillis).coerceIn(0f, 1f)
        }
    return END_BLUR + (START_BLUR - END_BLUR) * left
}
