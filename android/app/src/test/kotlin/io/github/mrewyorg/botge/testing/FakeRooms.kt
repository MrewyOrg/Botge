package io.github.mrewyorg.botge.testing

import io.github.mrewyorg.botge.core.game.MessageSocket
import io.github.mrewyorg.botge.core.game.SocketConnector

/** Hands out a new [FakeRoomSocket] for each connection and keeps them in order. */
class FakeRooms : SocketConnector {
    val sockets = mutableListOf<FakeRoomSocket>()
    val urls = mutableListOf<String>()

    /** The latest connection. */
    val latest: FakeRoomSocket
        get() = sockets.last()

    override fun connect(url: String): MessageSocket {
        urls += url
        return FakeRoomSocket().also { sockets += it }
    }
}
