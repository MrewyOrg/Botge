package io.github.mrewyorg.botge.core.game

/** Side effect emitted by [GuessSession]. */
public sealed interface GuessEffect {
    /**
     * Acquire a join ticket and open `/app/v1/game/ws` for [room].
     *
     * @property room Target room code or instance ID.
     */
    public data class Connect(
        val room: String,
    ) : GuessEffect

    /**
     * Send a command over the active Guess WebSocket.
     *
     * @property command Command to send, or `null` for an internal join handshake.
     * @property joinTicket Ticket when the command is a join handshake.
     */
    public data class SendCommand(
        val command: GameCommand?,
        val joinTicket: String? = null,
    ) : GuessEffect

    /** Close the active Guess WebSocket. */
    public data object CloseSocket : GuessEffect

    /**
     * Schedule an automatic reconnect attempt after [delayMillis].
     *
     * @property delayMillis Delay in milliseconds.
     */
    public data class ScheduleReconnect(
        val delayMillis: Long,
    ) : GuessEffect
}
