package io.github.mrewyorg.botge.core.game

import kotlinx.coroutines.CompletableDeferred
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
import java.net.ServerSocket
import java.net.Socket
import java.security.MessageDigest
import java.util.Base64
import java.util.concurrent.atomic.AtomicReference
import kotlin.concurrent.thread
import kotlin.test.AfterTest
import kotlin.test.BeforeTest
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.Duration.Companion.seconds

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
            val serverSocket = CompletableDeferred<WebSocket>()
            serve { socket ->
                socket.send("hello")
                socket.send("bytes".encodeUtf8())
                serverSocket.complete(socket)
            }
            val socket = connector.connect(url)

            withTimeout(TIMEOUT) {
                socket.send("join")
                assertEquals("join", received.receive())
                serverSocket.await().close(1000, null)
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

    @Test
    fun pingsByDefault() {
        assertEquals(15.seconds.inWholeMilliseconds.toInt(), connector.client.pingIntervalMillis)
    }

    @Test
    fun failsAConnectionThatStopsAnswering() =
        runBlocking<Unit> {
            ServerSocket(0).use { listener ->
                // Accepts the upgrade, then never reads or answers again, like a dead network.
                val accepted = AtomicReference<Socket>()
                val silent =
                    thread {
                        val socket = listener.accept().also(accepted::set)
                        val request = socket.getInputStream().bufferedReader()
                        val key =
                            generateSequence { request.readLine() }
                                .takeWhile { it.isNotEmpty() }
                                .first { it.startsWith("Sec-WebSocket-Key:", ignoreCase = true) }
                                .substringAfter(':')
                                .trim()
                        socket.getOutputStream().write(upgrade(key).toByteArray())
                        socket.getOutputStream().flush()
                    }
                val pinging = OkHttpSocketConnector(OkHttpClient(), 100.milliseconds)
                val socket = pinging.connect("ws://127.0.0.1:${listener.localPort}/game/ws")

                withTimeout(TIMEOUT) {
                    assertFailsWith<IOException> { socket.receive() }
                }
                socket.close()
                silent.join()
                accepted.get().close()
            }
        }

    private fun upgrade(key: String): String {
        val digest = MessageDigest.getInstance("SHA-1").digest((key + WEBSOCKET_GUID).toByteArray())
        val accept = Base64.getEncoder().encodeToString(digest)
        val lines =
            listOf(
                "HTTP/1.1 101 Switching Protocols",
                "Upgrade: websocket",
                "Connection: Upgrade",
                "Sec-WebSocket-Accept: $accept",
                "",
                "",
            )
        return lines.joinToString(CRLF)
    }

    private companion object {
        const val TIMEOUT = 10_000L

        /** The fixed GUID of the WebSocket handshake (RFC 6455). */
        const val WEBSOCKET_GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"

        /** The HTTP line ending. */
        const val CRLF = "\r\n"
    }
}
