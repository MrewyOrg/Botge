package io.github.mrewyorg.botge.core.sync

/** Current phase of the catalog watch WebSocket connection. */
public sealed interface WatchStatus {
    /** Watch loop has not been started yet. */
    public data object Idle : WatchStatus

    /** Fetching a one-use ticket or establishing the WebSocket connection. */
    public data object Connecting : WatchStatus

    /** Ticket accepted (`watching` received); listening for invalidations. */
    public data object Live : WatchStatus

    /**
     * Temporarily disconnected; waiting [delayMillis] before retrying.
     *
     * @property attempt Zero-based backoff attempt index.
     * @property delayMillis Scheduled retry delay in milliseconds.
     */
    public data class Disconnected(
        val attempt: Int,
        val delayMillis: Long,
    ) : WatchStatus

    /** Permanently stopped (explicit stop or non-member/auth rejection). */
    public data object Stopped : WatchStatus
}
