package io.github.mrewyorg.botge.core.game

import kotlinx.serialization.Serializable

/**
 * One player's row in the scoreboard.
 *
 * @property id The player's Discord account ID.
 * @property score Points in the current or last match.
 */
@Serializable
public data class GameScore(
    val id: String,
    val score: Int,
)
