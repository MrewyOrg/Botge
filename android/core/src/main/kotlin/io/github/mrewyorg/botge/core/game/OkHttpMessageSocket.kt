package io.github.mrewyorg.botge.core.game

import kotlinx.coroutines.channels.Channel
import kotlinx.coroutines.channels.ClosedReceiveChannelException
import okhttp3.OkHttpClient
import okhttp3.Request
import okhttp3.Response
import okhttp3.WebSocket
import okhttp3.WebSocketListener
import okio.ByteString
import java.io.IOException

/**
 * Buffers OkHttp's WebSocket callbacks into a channel the game reads in order.
 *
 * @param client The shared OkHttp client.
 * @param url The `ws` or `wss` URL.
 */
internal class OkHttpMessageSocket(
    client: OkHttpClient,
    url: String,
) : MessageSocket {
    private val incoming = Channel<String>(Channel.UNLIMITED)
    private val webSocket = client.newWebSocket(Request.Builder().url(url).build(), Listener())

    override suspend fun send(text: String) {
        if (!webSocket.send(text)) {
            throw IOException("The connection is closed.")
        }
    }

    override suspend fun receive(): String =
        try {
            incoming.receive()
        } catch (_: ClosedReceiveChannelException) {
            throw IOException("The connection closed.")
        }

    override fun close() {
        webSocket.close(NORMAL_CLOSURE, null)
        incoming.close()
    }

    /** Forwards frames and the end of the connection to [incoming]. */
    private inner class Listener : WebSocketListener() {
        override fun onMessage(
            webSocket: WebSocket,
            text: String,
        ) {
            incoming.trySend(text)
        }

        override fun onMessage(
            webSocket: WebSocket,
            bytes: ByteString,
        ) {
            incoming.trySend(bytes.utf8())
        }

        override fun onClosing(
            webSocket: WebSocket,
            code: Int,
            reason: String,
        ) {
            webSocket.close(NORMAL_CLOSURE, null)
            incoming.close()
        }

        override fun onFailure(
            webSocket: WebSocket,
            t: Throwable,
            response: Response?,
        ) {
            incoming.close(IOException("The connection failed.", t))
        }
    }

    private companion object {
        /** The WebSocket close code for a normal end. */
        const val NORMAL_CLOSURE = 1000
    }
}
