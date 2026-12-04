package io.github.mrewyorg.botge.core.game

import java.io.IOException

/**
 * A text WebSocket connection. Receive in one coroutine and send from another; closing ends both.
 */
public interface MessageSocket {
    /**
     * Sends [text] as a text frame.
     *
     * @param text The message.
     * @throws IOException when the connection is closed or failed.
     */
    public suspend fun send(text: String)

    /**
     * Waits for the next text frame; binary frames are read as UTF-8.
     *
     * @return The message text.
     * @throws IOException when the connection closes or fails.
     */
    public suspend fun receive(): String

    /** Closes the connection normally. */
    public fun close()
}
