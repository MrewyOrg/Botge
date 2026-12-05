package io.github.mrewyorg.botge.core.game

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.TEST_BASE_URL
import io.github.mrewyorg.botge.core.api.testApi
import io.github.mrewyorg.botge.core.net.FakeTransport
import io.github.mrewyorg.botge.core.net.text
import kotlinx.coroutines.test.runTest
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNull
import kotlin.test.assertTrue

class GameClientTest {
    private val transport = FakeTransport()
    private val socket = FakeSocket()
    private val urls = mutableListOf<String>()
    private val client =
        GameClient(testApi(transport)) { url ->
            urls += url
            socket
        }

    @Test
    fun joinsWithATicketAndPlays() =
        runTest {
            transport.respond(200, """{"ticket":"t1","userId":"42"}""")
            val room = requireNotNull(GameRoomCode.parse("k7qf2m"))

            val connection = client.join(room, "9")

            assertEquals("$TEST_BASE_URL/game/join", transport.requests.single().url)
            assertEquals(
                """{"guildId":"9","instanceId":"app-K7QF2M"}""",
                transport.requests.single().text,
            )
            assertEquals(listOf("wss://botge.test/app/v1/game/ws"), urls)
            assertEquals("""{"type":"join","ticket":"t1"}""", socket.sent.single())
            assertEquals("42", connection.userId)

            connection.send(GameCommand.Start)
            connection.send(GameCommand.Guess("KEKW"))
            connection.send(GameCommand.Guess("x".repeat(MAX_GUESS_BYTES + 1)))
            assertEquals(
                listOf("""{"type":"start"}""", """{"type":"guess","text":"KEKW"}"""),
                socket.sent.drop(1),
            )

            socket.deliver(
                "nonsense",
                """{"type":"hello"}""",
                """{"type":"state","state":{"phase":"round","round":-1,"rounds":1,""" +
                    """"roundMs":1,"players":[]}}""",
                """{"type":"state"}""",
                """{"type":"error","message":7}""",
                """{"type":"wrong"}""",
                """{"type":"state","state":{"phase":"round","round":2,"rounds":5,""" +
                    """"roundMs":20000,"remainingMs":-5,"players":[{"id":"42","score":3}],""" +
                    """"hint":"K__W","guesses":[{"id":"7","text":"KEK"}],"extra":1}}""",
                """{"type":"error","message":"Room is full."}""",
            )
            assertEquals(GameMessage.Wrong, connection.receive())
            val state = (connection.receive() as GameMessage.State).state
            assertEquals(GamePhase.Round, state.phase)
            assertEquals(0, state.remainingMillis)
            assertEquals("K__W", state.hint)
            assertEquals(listOf(GameGuess("7", "KEK")), state.guesses)
            assertEquals(GameMessage.Error("Room is full."), connection.receive())

            socket.drop()
            assertFailsWith<ApiError.Network> { connection.receive() }
            connection.close()
            assertTrue(socket.isClosed)
            assertFailsWith<ApiError.Network> { connection.send(GameCommand.Start) }
        }

    @Test
    fun closesTheSocketWhenTheJoinCannotBeSent() =
        runTest {
            transport.respond(200, """{"ticket":"t1","userId":"42"}""")
            socket.failsSending = true

            assertFailsWith<ApiError.Network> {
                client.join(GameRoomCode.random(), "9")
            }
            assertTrue(socket.isClosed)
        }

    @Test
    fun reportsTicketFailures() =
        runTest {
            transport.respond(429, """{"message":"Too many tickets."}""")
            val failure = assertFailsWith<ApiError.Busy> { client.join(GameRoomCode.random(), "9") }
            assertEquals("Too many tickets.", failure.explanation)
            assertTrue(urls.isEmpty())
        }

    @Test
    fun usesPlainSocketsForLocalServers() =
        runTest {
            val local = FakeTransport()
            local.respond(200, """{"ticket":"t","userId":"1"}""")
            GameClient(testApi(local, "http://10.0.2.2:8080/app/v1")) { url ->
                urls += url
                socket
            }.join(GameRoomCode.random(), "9")
            assertEquals(listOf("ws://10.0.2.2:8080/app/v1/game/ws"), urls)
        }

    @Test
    fun resolvesOnlySafeImageTokens() {
        assertEquals("$TEST_BASE_URL/game/image/a-B_9", client.imageUrl("a-B_9"))
        for (token in listOf("", "../x", "a/b", "a?b", "é")) {
            assertNull(client.imageUrl(token), token)
        }
    }
}
