package io.github.mrewyorg.botge.core.game

import io.github.mrewyorg.botge.core.internal.toCore
import io.github.mrewyorg.botge.core.internal.toFfi
import uniffi.botge_client_uniffi.GuessStateHandle
import uniffi.botge_client_uniffi.GameCommand as FfiGameCommand
import uniffi.botge_client_uniffi.GuessEffect as FfiGuessEffect

/**
 * Generation-fenced multiplayer Guess state machine backed by `botge-client-core`.
 *
 * @param maxAutoReconnect Maximum automatic reconnect attempts (`3` for mobile, `0` for desktop).
 */
public class GuessSession(
    maxAutoReconnect: Int = DEFAULT_MAX_AUTO_RECONNECT,
) : AutoCloseable {
    private val handle = GuessStateHandle(maxAutoReconnect.coerceAtLeast(0).toUInt())

    /** Current immutable Guess session snapshot. */
    public val state: GuessSessionSnapshot
        get() =
            GuessSessionSnapshot(
                generation = handle.generation().toLong(),
                isConnected = handle.connected(),
                room = handle.room(),
                snapshot = handle.snapshot()?.toCore(),
                userId = handle.userId(),
                draft = handle.draft(),
                wasWrong = handle.wasWrong(),
                notice = handle.notice(),
                reconnectAttempt = handle.reconnectAttempt().toInt(),
                isPlaying = handle.isPlaying(),
                needsLeaveConfirmation = handle.needsLeaveConfirmation(),
            )

    /**
     * Starts joining [room] and returns emitted [GuessEffect] items.
     *
     * @param room Target room ID.
     * @return Side effects to perform.
     */
    public fun beginJoin(room: String): List<GuessEffect> =
        handle.beginJoin(room).map { it.toCore() }

    /**
     * Handles an initial join failure before the socket ever joined.
     *
     * @param message Failure message.
     * @return Optional retry delay in milliseconds (always `null` for initial join).
     */
    public fun joinFailed(message: String): Long? = handle.joinFailed(message)?.toLong()

    /**
     * Marks the room connection as open and joined.
     *
     * @param room Joined room ID.
     * @param userId Signed-in user ID.
     */
    public fun joined(
        room: String,
        userId: String?,
    ) {
        handle.joined(room, userId)
    }

    /**
     * Applies an incoming [message] for [generation].
     *
     * @param generation Connection generation that received [message].
     * @param message Decoded room message.
     * @return Side effects to perform.
     */
    public fun onMessage(
        generation: Long,
        message: GameMessage,
    ): List<GuessEffect> =
        handle
            .onMessage(generation.coerceAtLeast(0L).toULong(), message.toFfi())
            .map { it.toCore() }

    /**
     * Updates the draft guess, truncating to the active round's hint length.
     *
     * @param text Typed draft text.
     */
    public fun setDraft(text: String) {
        handle.setDraft(text)
    }

    /**
     * Validates and consumes the current draft for submission.
     *
     * @return Trimmed guess when valid, or `null` when empty or oversized.
     */
    public fun prepareSubmit(): String? = handle.prepareSubmit()

    /**
     * Handles an unexpected socket disconnect for [generation].
     *
     * @param generation Disconnected connection generation.
     * @param reason Terminal notice if retries are exhausted.
     * @return Retry delay in milliseconds, or `null` when no retry is scheduled.
     */
    public fun onDisconnect(
        generation: Long,
        reason: String,
    ): Long? = handle.onDisconnect(generation.coerceAtLeast(0L).toULong(), reason)?.toLong()

    /**
     * Leaves the room and returns emitted [GuessEffect] items.
     *
     * @return Side effects to perform.
     */
    public fun leave(): List<GuessEffect> = handle.leave().map { it.toCore() }

    override fun close() {
        handle.close()
    }

    /** Default configuration constants. */
    public companion object {
        /** Default automatic reconnect count matching the Activity. */
        public const val DEFAULT_MAX_AUTO_RECONNECT: Int = 3
    }
}

internal fun FfiGuessEffect.toCore(): GuessEffect =
    when (this) {
        is FfiGuessEffect.Connect -> {
            GuessEffect.Connect(room)
        }

        is FfiGuessEffect.SendCommand -> {
            when (val cmd = command) {
                is FfiGameCommand.Join -> GuessEffect.SendCommand(null, cmd.ticket)
                FfiGameCommand.Start -> GuessEffect.SendCommand(GameCommand.Start)
                is FfiGameCommand.Guess -> GuessEffect.SendCommand(GameCommand.Guess(cmd.text))
            }
        }

        FfiGuessEffect.CloseSocket -> {
            GuessEffect.CloseSocket
        }

        is FfiGuessEffect.ScheduleReconnect -> {
            GuessEffect.ScheduleReconnect(delayMs.toLong())
        }
    }
