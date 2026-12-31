package io.github.mrewyorg.botge.core.parity

import io.github.mrewyorg.botge.core.game.GameCommand
import io.github.mrewyorg.botge.core.game.GameParser
import io.github.mrewyorg.botge.core.game.GamePhase
import io.github.mrewyorg.botge.core.game.GameScore
import io.github.mrewyorg.botge.core.game.GameState
import io.github.mrewyorg.botge.core.game.GuessEffect
import io.github.mrewyorg.botge.core.game.GuessSession
import io.github.mrewyorg.botge.core.game.MatchResult
import io.github.mrewyorg.botge.core.game.rank
import io.github.mrewyorg.botge.core.game.result
import io.github.mrewyorg.botge.core.game.roundBlur
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.jsonObject
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class GuessParityTest {
    private val traces = ParityFixtures.loadObject("parity/guess-traces.json")

    @Test
    fun snapshotChecksMatchParityTraces() {
        for (item in traces.arr("snapshotChecks")) {
            val entry = item.jsonObject
            val snapObj = entry.obj("snapshot")
            val players =
                snapObj.arr("players").map {
                    val p = it.jsonObject
                    GameScore(p.str("id"), p.int("score"))
                }
            val phaseName = snapObj.str("phase").replaceFirstChar(Char::uppercase)
            val state =
                GameState(
                    phase = GamePhase.valueOf(phaseName),
                    round = snapObj.int("round"),
                    rounds = snapObj.int("rounds"),
                    roundMillis = snapObj.int("roundMs"),
                    players = players,
                )
            assertEquals(entry.bool("expectedIsPlaying"), state.phase.isPlaying)
            val expectedResult =
                when (entry.obj("expectedMatchResult").str("kind")) {
                    "tie" -> MatchResult.Tie
                    "nobody_scored" -> MatchResult.NobodyScored
                    "won" -> MatchResult.Won(entry.obj("expectedMatchResult").str("player_id"))
                    else -> error("unexpected match result")
                }
            assertEquals(expectedResult, state.result)
            assertEquals(
                entry["expectedRank"]?.asOptObject()?.let { null }
                    ?: runCatching { entry.int("expectedRank") }.getOrNull(),
                state.rank(entry.str("userId")),
            )
            val blur =
                roundBlur(
                    remainingMillis = (entry.double("blurRemainingSecs") * 1_000.0).toLong(),
                    roundMillis = (entry.double("blurLengthSecs") * 1_000.0).toLong(),
                )
            assertEquals(entry.double("expectedBlur").toFloat(), blur, 1e-4f)
        }
    }

    @Test
    fun sessionTracesMatchParityTraces() {
        for (trace in traces.arr("sessionTraces")) {
            val entry = trace.jsonObject
            GuessSession(entry.int("maxAutoReconnect")).use { session ->
                for (step in entry.arr("steps")) {
                    runStep(session, step.jsonObject)
                }
                assertTrue(session.state.reconnectAttempt >= 0)
            }
        }
    }

    private fun runStep(
        session: GuessSession,
        step: JsonObject,
    ) {
        when (step.str("op")) {
            "beginJoin" -> {
                val effects = session.beginJoin(step.str("room"))
                assertEquals(listOf(GuessEffect.Connect(step.str("room"))), effects)
                assertEquals(step.long("expectedGeneration"), session.state.generation)
                assertEquals(step.bool("expectedConnected"), session.state.isConnected)
            }

            "joinFailed" -> {
                assertNull(session.joinFailed(step.str("message")))
                assertEquals(step.long("expectedGeneration"), session.state.generation)
                assertEquals(step.optStr("expectedNotice"), session.state.notice)
            }

            "joined" -> {
                session.joined(step.str("room"), step.optStr("userId"))
                assertEquals(step.long("expectedGeneration"), session.state.generation)
                assertEquals(step.bool("expectedConnected"), session.state.isConnected)
            }

            "onMessage" -> {
                assertMessageStep(session, step)
            }

            "setDraft" -> {
                session.setDraft(step.str("text"))
                assertEquals(step.str("expectedDraft"), session.state.draft)
            }

            "prepareSubmit" -> {
                val submitted = session.prepareSubmit()
                assertEquals(step.optStr("expectedSubmitted"), submitted)
                assertEquals(step.str("expectedDraft"), session.state.draft)
                assertEquals(step.bool("expectedWasWrong"), session.state.wasWrong)
                assertEquals(
                    GameParser.command(GameCommand.Guess(requireNotNull(submitted))),
                    """{"type":"guess","text":"$submitted"}""",
                )
            }

            "onDisconnect" -> {
                val delay = session.onDisconnect(step.long("generation"), step.str("reason"))
                assertEquals(runCatching { step.long("expectedRetryDelayMs") }.getOrNull(), delay)
                assertEquals(step.long("expectedGeneration"), session.state.generation)
                step.optStr("expectedNotice")?.let { assertEquals(it, session.state.notice) }
            }

            "leave" -> {
                assertEquals(listOf(GuessEffect.CloseSocket), session.leave())
                assertEquals(step.long("expectedGeneration"), session.state.generation)
                assertEquals(step.bool("expectedConnected"), session.state.isConnected)
                assertEquals(step.optStr("expectedRoom"), session.state.room)
            }

            else -> {
                error("unexpected guess op ${step.str("op")}")
            }
        }
    }

    private fun assertMessageStep(
        session: GuessSession,
        step: JsonObject,
    ) {
        val msg = requireNotNull(GameParser.message(step.obj("message").toString()))
        assertEquals(emptyList(), session.onMessage(step.long("generation"), msg))
        step["expectedWasWrong"]?.let {
            assertEquals(step.bool("expectedWasWrong"), session.state.wasWrong)
        }
        step["expectedIsPlaying"]?.let {
            assertEquals(step.bool("expectedIsPlaying"), session.state.isPlaying)
        }
        step["expectedNeedsLeaveConfirmation"]?.let {
            assertEquals(
                step.bool("expectedNeedsLeaveConfirmation"),
                session.state.needsLeaveConfirmation,
            )
        }
        step["expectedGeneration"]?.let {
            assertEquals(step.long("expectedGeneration"), session.state.generation)
        }
        step["expectedConnected"]?.let {
            assertEquals(step.bool("expectedConnected"), session.state.isConnected)
        }
        if ("expectedNotice" in step) {
            assertEquals(step.optStr("expectedNotice"), session.state.notice)
        }
    }
}
