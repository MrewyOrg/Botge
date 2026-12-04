package io.github.mrewyorg.botge.testing

import io.github.mrewyorg.botge.core.game.MessageSocket
import kotlinx.coroutines.channels.Channel
import kotlinx.coroutines.channels.ClosedReceiveChannelException
import java.io.IOException

/** A Guess room connection that records sent text and replays delivered messages, for tests. */
class FakeRoomSocket : MessageSocket {
    val sent = mutableListOf<String>()
    var isClosed = false
        private set
    private val incoming = Channel<String>(Channel.UNLIMITED)

    fun deliver(vararg texts: String) {
        texts.forEach { incoming.trySend(it) }
    }

    fun drop() {
        incoming.close()
    }

    override suspend fun send(text: String) {
        if (isClosed) {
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
