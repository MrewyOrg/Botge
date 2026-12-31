package io.github.mrewyorg.botge.core.sync

/** Input event fed into the watch reducer. */
public sealed interface WatchEventInput {
    /** Start or restart watching. */
    public data object Start : WatchEventInput

    /**
     * `/app/v1/catalog/watch` issued a one-use ticket.
     *
     * @property ticket One-use ticket to send once the socket opens.
     */
    public data class TicketIssued(
        val ticket: String,
    ) : WatchEventInput

    /** `/app/v1/catalog/watch` rejected the caller (non-member or `401`). */
    public data object TicketRejectedAuth : WatchEventInput

    /** `/app/v1/catalog/watch` failed with a transient network or 5xx error. */
    public data object TicketTransientError : WatchEventInput

    /** WebSocket transport opened cleanly. */
    public data object SocketOpen : WatchEventInput

    /**
     * Valid JSON frame decoded from `/app/v1/catalog/ws`.
     *
     * @property event Decoded watch frame.
     */
    public data class Frame(
        val event: WatchEvent,
    ) : WatchEventInput

    /** Non-JSON or unexpected WebSocket frame received. */
    public data object MalformedFrame : WatchEventInput

    /** WebSocket transport closed. */
    public data object SocketClosed : WatchEventInput

    /** Backoff retry timer expired. */
    public data object RetryTimerFired : WatchEventInput

    /** Stop watching (for example, guild switch or teardown). */
    public data object Stop : WatchEventInput
}
