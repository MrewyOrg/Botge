package io.github.mrewyorg.botge.guess

import android.os.SystemClock
import androidx.lifecycle.ViewModel
import androidx.lifecycle.viewModelScope
import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.game.GameClient
import io.github.mrewyorg.botge.core.game.GameCommand
import io.github.mrewyorg.botge.core.game.GameConnection
import io.github.mrewyorg.botge.core.game.GameRoomCode
import io.github.mrewyorg.botge.core.game.limitedGuess
import kotlinx.coroutines.Job
import kotlinx.coroutines.delay
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asStateFlow
import kotlinx.coroutines.flow.update
import kotlinx.coroutines.launch

/**
 * One server's Guess room: the connection, the room state and the guess.
 *
 * The match keeps going while other destinations show. After a dropped connection it joins again
 * after 1, 2 and 4 seconds, like the Activity, then offers to try again.
 *
 * @param game Joins rooms.
 * @param guildId The Discord server ID.
 * @param onSignedOut Logs out when Discord no longer accepts the login.
 * @param reconnectDelays Waits before each automatic reconnect, in milliseconds.
 * @param clock The monotonic clock, in milliseconds.
 */
class GuessViewModel(
    private val game: GameClient,
    private val guildId: String,
    private val onSignedOut: () -> Unit,
    private val reconnectDelays: List<Long> = RECONNECT_DELAYS,
    private val clock: () -> Long = SystemClock::elapsedRealtime,
) : ViewModel() {
    private val state = MutableStateFlow(GuessUiState())
    private var playing: Job? = null
    private var connection: GameConnection? = null

    /** What the Guess tab shows. */
    val uiState: StateFlow<GuessUiState> = state.asStateFlow()

    /**
     * Opens [room] and joins it.
     *
     * @param room The room to join.
     */
    fun open(room: GameRoomCode) {
        state.value = GuessUiState(room = room)
        play()
    }

    /** Leaves the room, which frees the player's place in it. */
    fun leave() {
        playing?.cancel()
        state.value = GuessUiState()
    }

    /** Tries again after the connection failed. */
    fun retry() {
        if (state.value.room != null) {
            state.update { it.copy(connection = GuessConnection.Joining) }
            play()
        }
    }

    /** Starts a match; the room ignores it while one is running. */
    fun start() {
        send(GameCommand.Start)
    }

    /**
     * Updates the typed guess, cut to the hint's length while a round is open.
     *
     * @param text The field's text.
     */
    fun updateGuess(text: String) {
        state.update { it.copy(guess = it.game?.limitedGuess(text) ?: text) }
    }

    /** Sends the typed guess and clears the field. */
    fun submitGuess() {
        val text = state.value.guess.trim()
        if (!state.value.isGuessing || text.isEmpty()) {
            return
        }
        state.update { it.copy(guess = "") }
        send(GameCommand.Guess(text))
    }

    override fun onCleared() {
        playing?.cancel()
    }

    private fun send(command: GameCommand) {
        val open = connection ?: return
        viewModelScope.launch {
            try {
                open.send(command)
            } catch (_: ApiError) {
                // The receiving loop notices the closed connection and reconnects.
            }
        }
    }

    private fun play() {
        playing?.cancel()
        val room = state.value.room ?: return
        playing =
            viewModelScope.launch {
                var failures = 0
                var keepsTrying = true
                while (keepsTrying) {
                    val error =
                        try {
                            val joined = game.join(room, guildId)
                            failures = 0
                            run(joined)
                        } catch (error: ApiError) {
                            error
                        }
                    keepsTrying = waitToReconnect(error, failures++)
                }
            }
    }

    /**
     * Decides whether to join again after a connection ended, and waits before it.
     *
     * @param error Why the connection ended.
     * @param failures Failed joins in a row before this one.
     * @return Whether to join again.
     */
    private suspend fun waitToReconnect(
        error: ApiError,
        failures: Int,
    ): Boolean =
        when {
            error is ApiError.SignedOut -> {
                onSignedOut()
                false
            }

            state.value.connection is GuessConnection.Failed -> {
                false
            }

            failures >= reconnectDelays.size -> {
                state.update { it.copy(connection = GuessConnection.Failed(error = error)) }
                false
            }

            else -> {
                state.update { it.copy(connection = GuessConnection.Reconnecting) }
                delay(reconnectDelays[failures])
                true
            }
        }

    /**
     * Receives messages from one connection until it ends or the room refuses the player.
     *
     * @param joined The open connection.
     * @return Why the connection ended.
     */
    private suspend fun run(joined: GameConnection): ApiError {
        connection = joined
        state.update { it.copy(player = joined.userId) }
        try {
            while (state.value.connection !is GuessConnection.Failed) {
                val message = joined.receive()
                state.update { it.applying(message, clock(), game::imageUrl) }
            }
            return ApiError.PermissionDenied("")
        } catch (error: ApiError) {
            return error
        } finally {
            joined.close()
            if (connection === joined) {
                connection = null
            }
        }
    }

    private companion object {
        /** The Activity's reconnect waits, in milliseconds. */
        val RECONNECT_DELAYS = listOf(1_000L, 2_000L, 4_000L)
    }
}
