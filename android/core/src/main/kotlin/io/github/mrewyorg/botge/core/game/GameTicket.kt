package io.github.mrewyorg.botge.core.game

import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable

/**
 * A one-use ticket for a Guess room connection, from `POST /game/join`.
 *
 * @property ticket Presented in the connection's first message within 30 seconds.
 * @property userId The signed-in user's Discord account ID, to find their scoreboard row.
 */
@Serializable
internal data class GameTicket(
    val ticket: String,
    @SerialName("userId") val userId: String,
)
