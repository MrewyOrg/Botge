package io.github.mrewyorg.botge.core.game

/** Opens WebSocket connections. */
public fun interface SocketConnector {
    /**
     * Starts connecting to [url]; failures surface on the first send or receive.
     *
     * @param url A `ws` or `wss` URL.
     * @return The connection.
     */
    public fun connect(url: String): MessageSocket
}
