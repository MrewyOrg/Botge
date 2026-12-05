package io.github.mrewyorg.botge.guess

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.game.GameClient
import io.github.mrewyorg.botge.core.game.GameCommand
import io.github.mrewyorg.botge.core.game.GameConnection
import io.github.mrewyorg.botge.core.game.GameRoomCode
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.delay
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.update
import kotlinx.coroutines.launch

/**
 * Joins a Guess room and keeps it joined: after a dropped connection it joins again after each of
 * [reconnectDelays], like the Activity, then marks the room failed. A connection counts as working
 * only once the room has sent a message, so a WebSocket that never opens is not retried forever.
 *
 * @param game Joins rooms.
 * @param state The Guess tab's state, which the room's messages update.
 * @param reconnectDelays Waits before each automatic reconnect, in milliseconds.
 * @param clock The monotonic clock, in milliseconds.
 * @param onSignedOut Logs out when Discord no longer accepts the login.
 */
internal class GuessRoomSession(
    private val game: GameClient,
    private val state: MutableStateFlow<GuessUiState>,
    private val reconnectDelays: List<Long>,
    private val clock: () -> Long,
    private val onSignedOut: () -> Unit,
) {
    private var connection: GameConnection? = null

    /**
     * Plays in [room] until the room fails, refuses the player or the caller is cancelled.
     *
     * @param room The room.
     * @param guildId The server's Discord ID.
     */
    suspend fun play(
        room: GameRoomCode,
        guildId: String,
    ) {
        var failures = 0
        var keepsTrying = true
        while (keepsTrying) {
            val error =
                try {
                    receive(game.join(room, guildId)) { failures = 0 }
                } catch (error: ApiError) {
                    error
                }
            keepsTrying = waitToReconnect(error, failures++)
        }
    }

    /**
     * Sends [command] over the open connection, if there is one.
     *
     * @param scope Runs the send.
     * @param command The command.
     */
    fun send(
        scope: CoroutineScope,
        command: GameCommand,
    ) {
        val open = connection ?: return
        scope.launch {
            try {
                open.send(command)
            } catch (_: ApiError) {
                // The receiving loop notices the closed connection and reconnects.
            }
        }
    }

    /**
     * Decides whether to join again after a connection ended, and waits before it.
     *
     * @param error Why the connection ended.
     * @param failures Failed connections in a row before this one.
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
     * @param onWorking Runs once the room has sent its first message, which proves the connection.
     * @return Why the connection ended.
     */
    private suspend fun receive(
        joined: GameConnection,
        onWorking: () -> Unit,
    ): ApiError {
        connection = joined
        state.update { it.copy(player = joined.userId) }
        try {
            var isWorking = false
            while (state.value.connection !is GuessConnection.Failed) {
                val message = joined.receive()
                if (!isWorking) {
                    isWorking = true
                    onWorking()
                }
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
}
