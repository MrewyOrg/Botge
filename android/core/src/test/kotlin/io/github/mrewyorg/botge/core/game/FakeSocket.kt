package io.github.mrewyorg.botge.core.game

import kotlinx.coroutines.channels.Channel
import kotlinx.coroutines.channels.ClosedReceiveChannelException
import java.io.IOException

/** A socket that records sent text and replays queued messages, for tests. */
class FakeSocket : MessageSocket {
    val sent = mutableListOf<String>()
    var isClosed = false
        private set
    var failsSending = false
    private val incoming = Channel<String>(Channel.UNLIMITED)

    fun deliver(vararg texts: String) {
        texts.forEach { incoming.trySend(it) }
    }

    fun drop() {
        incoming.close()
    }

    override suspend fun send(text: String) {
        if (failsSending || isClosed) {
            throw IOException("closed")
        }
        sent += text
    }

    override suspend fun receive(): String =
        try {
            incoming.receive()
        } catch (_: ClosedReceiveChannelException) {
            throw IOException("closed")
        }

    override fun close() {
        isClosed = true
        incoming.close()
    }
}
