package io.github.mrewyorg.botge.guess

import io.github.mrewyorg.botge.core.game.GameRoomCode

/**
 * What the Guess tab can ask for.
 *
 * @property onOpen Opens a room.
 * @property onLeave Leaves the room.
 * @property onRetry Joins again after a failure.
 * @property onStart Starts a match.
 * @property onGuessChange Updates the typed guess.
 * @property onSubmit Sends the typed guess.
 * @property onWrongGuessShown Records that the screen showed the latest wrong guess.
 */
data class GuessActions(
    val onOpen: (GameRoomCode) -> Unit = {},
    val onLeave: () -> Unit = {},
    val onRetry: () -> Unit = {},
    val onStart: () -> Unit = {},
    val onGuessChange: (String) -> Unit = {},
    val onSubmit: () -> Unit = {},
    val onWrongGuessShown: () -> Unit = {},
)
