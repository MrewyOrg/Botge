package io.github.mrewyorg.botge.guess

import io.github.mrewyorg.botge.core.api.ApiError

/** Whether the Guess room is reachable. */
sealed interface GuessConnection {
    /** Receiving the room's state. */
    data object Connected : GuessConnection

    /** Joining the room for the first time. */
    data object Joining : GuessConnection

    /** The connection dropped; the app is joining again. */
    data object Reconnecting : GuessConnection

    /**
     * The room cannot be reached.
     *
     * @property roomMessage The room's own explanation, when it refused the player.
     * @property error The request failure otherwise.
     */
    data class Failed(
        val roomMessage: String? = null,
        val error: ApiError? = null,
    ) : GuessConnection
}
