package io.github.mrewyorg.botge.core.game

import kotlinx.serialization.Serializable

/**
 * A wrong guess shown to the whole room.
 *
 * @property id The Discord account ID of the player who guessed.
 * @property text The guess, shortened by the server to 40 characters.
 */
@Serializable
public data class GameGuess(
    val id: String,
    val text: String,
)
