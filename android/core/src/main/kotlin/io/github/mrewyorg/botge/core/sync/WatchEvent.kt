package io.github.mrewyorg.botge.core.sync

/** Messages received from `/app/v1/catalog/ws`. */
public sealed interface WatchEvent {
    /** Subscription accepted. */
    public data object Watching : WatchEvent

    /** Guild catalog may have changed; reload via HTTP. */
    public data object Changed : WatchEvent

    /**
     * Server rejected or terminated the watch stream.
     *
     * @property message Human-readable error message.
     */
    public data class Error(
        val message: String,
    ) : WatchEvent
}
