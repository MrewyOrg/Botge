package io.github.mrewyorg.botge.guess

import androidx.lifecycle.ViewModelProvider
import androidx.lifecycle.ViewModelStore
import androidx.lifecycle.viewmodel.initializer
import androidx.lifecycle.viewmodel.viewModelFactory
import io.github.mrewyorg.botge.app.ServerStatus
import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.SharedGuild
import io.github.mrewyorg.botge.core.game.GamePhase
import io.github.mrewyorg.botge.core.game.GameRoomCode
import io.github.mrewyorg.botge.core.game.MatchProgress
import io.github.mrewyorg.botge.testing.TICKET_JSON
import io.github.mrewyorg.botge.testing.TestContainer
import io.github.mrewyorg.botge.testing.stateMessage
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.ExperimentalCoroutinesApi
import kotlinx.coroutines.test.StandardTestDispatcher
import kotlinx.coroutines.test.TestScope
import kotlinx.coroutines.test.advanceTimeBy
import kotlinx.coroutines.test.advanceUntilIdle
import kotlinx.coroutines.test.resetMain
import kotlinx.coroutines.test.runCurrent
import kotlinx.coroutines.test.runTest
import kotlinx.coroutines.test.setMain
import org.junit.After
import org.junit.Before
import org.junit.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

@OptIn(ExperimentalCoroutinesApi::class)
class GuessViewModelTest {
    private val dispatcher = StandardTestDispatcher()
    private val container = TestContainer(signedIn = true)
    private val room = requireNotNull(GameRoomCode.parse("K7QF2M"))
    private var signedOut = false
    private val status = ServerStatus()

    @Before
    fun setMain() {
        Dispatchers.setMain(dispatcher)
    }

    @After
    fun resetMain() {
        Dispatchers.resetMain()
    }

    private fun TestScope.viewModel(
        reconnectDelays: List<Long> = listOf(DELAY, DELAY, DELAY),
    ): GuessViewModel {
        val viewModel =
            GuessViewModel(
                container.setup.let { (it as io.github.mrewyorg.botge.app.AppSetup.Ready).game },
                SharedGuild("9", "Botge Lounge"),
                container.notifier,
                onSignedOut = { signedOut = true },
                status = status,
                reconnectDelays = reconnectDelays,
                clock = { NOW },
            )
        runCurrent()
        return viewModel
    }

    @Test
    fun joinsStartsAndGuesses() =
        runTest(dispatcher) {
            container.transport.route("/game/join", 200, TICKET_JSON)
            val viewModel = viewModel()

            viewModel.open(room)
            advanceUntilIdle()
            val socket = container.rooms.latest
            assertEquals("""{"type":"join","ticket":"t1"}""", socket.sent.single())
            assertEquals(GuessConnection.Joining, viewModel.uiState.value.connection)

            socket.deliver(stateMessage("lobby"))
            advanceUntilIdle()
            assertEquals(GuessConnection.Connected, viewModel.uiState.value.connection)
            assertEquals("42", viewModel.uiState.value.player)
            viewModel.start()
            viewModel.submitGuess()
            advanceUntilIdle()
            assertEquals("""{"type":"start"}""", socket.sent.last())

            socket.deliver(
                stateMessage(
                    "round",
                    """"round":1,"remainingMs":20000,"hint":"K__W","image":"tok-1"""",
                ),
            )
            advanceUntilIdle()
            val round = viewModel.uiState.value
            assertTrue(round.isGuessing)
            assertEquals(NOW, round.receivedAt)
            assertEquals("https://botge.test/app/v1/game/image/tok-1", round.imageUrl)
            assertEquals(MatchProgress(1, 5, 20_000, 3, 1, 2), container.notifier.shown["9"])

            viewModel.updateGuess("KEKWait")
            assertEquals("KEKW", viewModel.uiState.value.guess)
            viewModel.submitGuess()
            advanceUntilIdle()
            assertEquals("""{"type":"guess","text":"KEKW"}""", socket.sent.last())
            assertEquals("", viewModel.uiState.value.guess)
            viewModel.updateGuess("   ")
            viewModel.submitGuess()

            socket.deliver("""{"type":"wrong"}""")
            advanceUntilIdle()
            assertEquals(1, viewModel.uiState.value.wrongGuesses)
            viewModel.updateGuess("KE")
            socket.deliver(stateMessage("round", """"round":1,"hint":"K__W""""))
            advanceUntilIdle()
            assertEquals("KE", viewModel.uiState.value.guess)
            socket.deliver(stateMessage("round", """"round":2,"hint":"P___""""))
            advanceUntilIdle()
            assertEquals("", viewModel.uiState.value.guess)
            assertNull(viewModel.uiState.value.imageUrl)
            assertEquals(3, socket.sent.size)

            viewModel.leave()
            advanceUntilIdle()
            assertTrue(socket.isClosed)
            assertNull(viewModel.uiState.value.room)
            assertTrue(container.notifier.shown.isEmpty())
        }

    @Test
    fun reconnectsAfterDropsThenOffersToRetry() =
        runTest(dispatcher) {
            container.transport.route("/game/join", 200, TICKET_JSON)
            container.transport.route("/game/join", 200, TICKET_JSON)
            container.transport.route("/game/join", 503, """{"message":"Busy."}""")
            val viewModel = viewModel()
            viewModel.open(room)
            advanceUntilIdle()
            container.rooms.latest.deliver(stateMessage("lobby"))
            advanceUntilIdle()

            container.rooms.latest.drop()
            runCurrent()
            assertEquals(GuessConnection.Reconnecting, viewModel.uiState.value.connection)
            advanceTimeBy(DELAY + 1)
            runCurrent()
            assertEquals(2, container.rooms.sockets.size)

            container.rooms.latest.drop()
            advanceUntilIdle()
            val failed = assertIs<GuessConnection.Failed>(viewModel.uiState.value.connection)
            assertEquals(ApiError.Busy("Busy."), failed.error)

            container.transport.route("/game/join", 200, TICKET_JSON)
            viewModel.retry()
            assertEquals(GuessConnection.Joining, viewModel.uiState.value.connection)
            advanceUntilIdle()
            assertEquals(3, container.rooms.sockets.size)
            container.rooms.latest.deliver(stateMessage("lobby"))
            advanceUntilIdle()
            assertEquals(GuessConnection.Connected, viewModel.uiState.value.connection)
            viewModel.leave()
        }

    @Test
    fun stopsWhenTheRoomRefusesThePlayer() =
        runTest(dispatcher) {
            container.transport.route("/game/join", 200, TICKET_JSON)
            val viewModel = viewModel()
            viewModel.open(room)
            advanceUntilIdle()

            container.rooms.latest.deliver("""{"type":"error","message":"This room is full."}""")
            advanceUntilIdle()

            val failed = assertIs<GuessConnection.Failed>(viewModel.uiState.value.connection)
            assertEquals("This room is full.", failed.roomMessage)
            assertEquals(1, container.rooms.sockets.size)
            assertTrue(container.rooms.latest.isClosed)
        }

    @Test
    fun signsOutWhenTheLoginExpires() =
        runTest(dispatcher) {
            container.transport.route("/game/join", 401, """{"message":"Log in again."}""")
            val viewModel = viewModel()

            viewModel.open(room)
            advanceUntilIdle()

            assertTrue(signedOut)
            assertTrue(container.rooms.sockets.isEmpty())
            viewModel.retry()
            viewModel.leave()
            viewModel.retry()
            advanceUntilIdle()
            assertNull(viewModel.uiState.value.room)
        }

    @Test
    fun ignoresGuessesOutsideARound() =
        runTest(dispatcher) {
            container.transport.route("/game/join", 200, TICKET_JSON)
            val viewModel = viewModel()
            viewModel.updateGuess("anything")
            viewModel.submitGuess()
            viewModel.start()
            viewModel.open(room)
            advanceUntilIdle()
            container.rooms.latest.deliver(
                stateMessage("reveal", """"answer":"KEKW","winner":"42","points":3"""),
            )
            advanceUntilIdle()

            viewModel.updateGuess("longer than the answer")
            viewModel.submitGuess()
            advanceUntilIdle()
            assertEquals(
                GamePhase.Reveal,
                viewModel.uiState.value.game
                    ?.phase,
            )
            assertEquals(1, container.rooms.latest.sent.size)
        }

    @Test
    fun givesUpAfterTheDefaultWaitsWhenTheRoomNeverAnswers() =
        runTest(dispatcher) {
            // The ticket works every time, but each connection drops before the room says anything,
            // as when a proxy blocks WebSockets; this must not retry forever.
            container.transport.route("/game/join", 200, TICKET_JSON)
            val viewModel = viewModel(reconnectDelays = listOf(1_000L, 2_000L, 4_000L))
            viewModel.open(room)
            runCurrent()
            assertEquals(1, container.rooms.sockets.size)

            for ((attempt, wait) in listOf(1_000L, 2_000L, 4_000L).withIndex()) {
                container.rooms.latest.drop()
                runCurrent()
                assertEquals(GuessConnection.Reconnecting, viewModel.uiState.value.connection)
                advanceTimeBy(wait - 1)
                runCurrent()
                assertEquals(attempt + 1, container.rooms.sockets.size)
                advanceTimeBy(1)
                runCurrent()
                assertEquals(attempt + 2, container.rooms.sockets.size)
            }
            container.rooms.latest.drop()
            advanceUntilIdle()

            val failed = assertIs<GuessConnection.Failed>(viewModel.uiState.value.connection)
            assertEquals(ApiError.Network, failed.error)
            assertEquals(4, container.rooms.sockets.size)
            assertTrue(container.notifier.shown.isEmpty())
        }

    @Test
    fun aConnectionThatWorkedStartsTheWaitsAgain() =
        runTest(dispatcher) {
            container.transport.route("/game/join", 200, TICKET_JSON)
            val viewModel = viewModel()
            viewModel.open(room)
            runCurrent()

            repeat(5) {
                container.rooms.latest.deliver(stateMessage("lobby"))
                runCurrent()
                container.rooms.latest.drop()
                runCurrent()
                advanceTimeBy(DELAY + 1)
                runCurrent()
            }

            assertEquals(6, container.rooms.sockets.size)
            assertIs<GuessConnection.Reconnecting>(viewModel.uiState.value.connection)
            viewModel.leave()
        }

    @Test
    fun showsEachWrongGuessOnce() =
        runTest(dispatcher) {
            container.transport.route("/game/join", 200, TICKET_JSON)
            val viewModel = viewModel()
            viewModel.open(room)
            advanceUntilIdle()
            val socket = container.rooms.latest
            socket.deliver(stateMessage("round", """"round":1,"remainingMs":20000,"hint":"K__W""""))
            advanceUntilIdle()

            viewModel.updateGuess("PEPE")
            viewModel.submitGuess()
            socket.deliver("""{"type":"wrong"}""")
            advanceUntilIdle()
            val wrong = viewModel.uiState.value
            assertTrue(wrong.hasNewWrongGuess)
            assertTrue(wrong.isLastGuessWrong)

            viewModel.wrongGuessShown()
            assertFalse(viewModel.uiState.value.hasNewWrongGuess)
            viewModel.updateGuess("KE")
            assertTrue(viewModel.uiState.value.isLastGuessWrong)
            viewModel.submitGuess()
            assertFalse(viewModel.uiState.value.isLastGuessWrong)

            socket.deliver("""{"type":"wrong"}""")
            socket.deliver(stateMessage("round", """"round":2,"hint":"P___""""))
            advanceUntilIdle()
            val next = viewModel.uiState.value
            assertTrue(next.hasNewWrongGuess)
            assertFalse(next.isLastGuessWrong)
            viewModel.leave()
        }

    @Test
    fun asksForTheNotificationPermissionOncePerRoom() =
        runTest(dispatcher) {
            container.transport.route("/game/join", 200, TICKET_JSON)
            val viewModel = viewModel()
            assertFalse(viewModel.uiState.value.asksNotificationPermission)

            viewModel.open(room)
            assertTrue(viewModel.uiState.value.asksNotificationPermission)
            viewModel.notificationPermissionAsked()
            advanceUntilIdle()
            assertFalse(viewModel.uiState.value.asksNotificationPermission)

            viewModel.open(requireNotNull(GameRoomCode.parse("ABCDEF")))
            assertTrue(viewModel.uiState.value.asksNotificationPermission)
            viewModel.leave()
        }

    @Test
    fun reportsTheMatchAndEndsItWithItsScope() =
        runTest(dispatcher) {
            container.transport.route("/game/join", 200, TICKET_JSON)
            val store = ViewModelStore()
            val viewModel =
                ViewModelProvider.create(
                    store,
                    viewModelFactory { initializer { viewModel() } },
                )[GuessViewModel::class]
            viewModel.open(room)
            advanceUntilIdle()
            container.rooms.latest.deliver(
                stateMessage("round", """"round":1,"remainingMs":20000,"hint":"K__W""""),
            )
            advanceUntilIdle()
            assertTrue(status.isPlayingGuess.value)
            viewModel.updateGuild(SharedGuild("9", "Renamed Lounge"))
            viewModel.updateGuild(SharedGuild("8", "Another server"))
            advanceUntilIdle()
            assertEquals(setOf("9"), container.notifier.shown.keys)

            store.clear()
            advanceUntilIdle()

            assertFalse(status.isPlayingGuess.value)
            assertTrue(container.notifier.shown.isEmpty())
            assertTrue(container.rooms.latest.isClosed)
        }

    private companion object {
        const val DELAY = 1_000L
        const val NOW = 5_000L
    }
}
