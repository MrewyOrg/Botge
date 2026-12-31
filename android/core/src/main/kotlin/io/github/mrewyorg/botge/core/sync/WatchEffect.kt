package io.github.mrewyorg.botge.core.sync

/** Side effect emitted by the watch reducer. */
public sealed interface WatchEffect {
    /** Request a fresh one-use ticket via `POST /app/v1/catalog/watch`. */
    public data object FetchTicket : WatchEffect

    /** Open a WebSocket connection to `/app/v1/catalog/ws`. */
    public data object OpenSocket : WatchEffect

    /**
     * Send the watch command carrying [ticket].
     *
     * @property ticket One-use watch ticket.
     */
    public data class SendWatch(
        val ticket: String,
    ) : WatchEffect

    /** Close the active WebSocket connection. */
    public data object CloseSocket : WatchEffect

    /** Reload the guild catalog from `POST /app/v1/catalog`. */
    public data object RefreshCatalog : WatchEffect

    /**
     * Schedule [WatchEventInput.RetryTimerFired] after [delayMillis].
     *
     * @property delayMillis Delay in milliseconds (`1000..=30000`).
     */
    public data class ScheduleRetry(
        val delayMillis: Long,
    ) : WatchEffect
}
