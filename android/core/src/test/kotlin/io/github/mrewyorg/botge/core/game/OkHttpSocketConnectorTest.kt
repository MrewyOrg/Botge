package io.github.mrewyorg.botge.core.game

import kotlinx.coroutines.channels.Channel
import kotlinx.coroutines.runBlocking
import kotlinx.coroutines.withTimeout
import mockwebserver3.MockResponse
import mockwebserver3.MockWebServer
import okhttp3.OkHttpClient
import okhttp3.Response
import okhttp3.WebSocket
import okhttp3.WebSocketListener
import okio.ByteString.Companion.encodeUtf8
import java.io.IOException
import kotlin.test.AfterTest
import kotlin.test.BeforeTest
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class OkHttpSocketConnectorTest {
    private val server = MockWebServer()
    private val received = Channel<String>(Channel.UNLIMITED)
    private val connector = OkHttpSocketConnector(OkHttpClient())

    private val url: String
        get() = server.url("/game/ws").toString().replace("http://", "ws://")

    @BeforeTest
    fun start() {
        server.start()
    }

    @AfterTest
    fun stop() {
        server.close()
    }

    private fun serve(onOpen: (WebSocket) -> Unit) {
        val listener =
            object : WebSocketListener() {
                override fun onOpen(
                    webSocket: WebSocket,
                    response: Response,
                ) {
                    onOpen(webSocket)
                }

                override fun onMessage(
                    webSocket: WebSocket,
                    text: String,
                ) {
                    received.trySend(text)
                }
            }
        server.enqueue(MockResponse.Builder().webSocketUpgrade(listener).build())
    }

    @Test
    fun exchangesTextAndBinaryFrames() =
        runBlocking<Unit> {
            serve { socket ->
                socket.send("hello")
                socket.send("bytes".encodeUtf8())
                socket.close(1000, null)
            }
            val socket = connector.connect(url)

            withTimeout(TIMEOUT) {
                socket.send("join")
                assertEquals("join", received.receive())
                assertEquals("hello", socket.receive())
                assertEquals("bytes", socket.receive())
                assertFailsWith<IOException> { socket.receive() }
            }
            socket.close()
            assertFailsWith<IOException> { socket.send("late") }
        }

    @Test
    fun reportsFailedConnections() =
        runBlocking<Unit> {
            server.enqueue(MockResponse.Builder().code(404).build())
            val socket = connector.connect(url)

            withTimeout(TIMEOUT) {
                assertFailsWith<IOException> { socket.receive() }
            }
        }

    private companion object {
        const val TIMEOUT = 10_000L
    }
}
