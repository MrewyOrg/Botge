package io.github.mrewyorg.botge.core.game

import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class GameStateTest {
    @Test
    fun parsesTypedAndSharedRoomCodes() {
        assertEquals("K7QF2M", GameRoomCode.parse(" app-k7qf2m ")?.code)
        assertEquals("app-AB", GameRoomCode.parse("AB")?.instanceId)
        for (text in listOf("", "app-", "a b", "é", "x".repeat(33))) {
            assertNull(GameRoomCode.parse(text), text)
        }
        val code = GameRoomCode.random(Random(1)).code
        assertEquals(GameRoomCode.LENGTH, code.length)
        assertTrue(code.none { it in "01ILO" })
        assertEquals(GameRoomCode.random(Random(1)), GameRoomCode.random(Random(1)))
        assertNotEquals(GameRoomCode.random(), GameRoomCode.random())
    }

    @Test
    fun knowsWhenAMatchIsPlaying() {
        val playing = GamePhase.entries.filter(GamePhase::isPlaying)
        assertEquals(
            listOf(GamePhase.Loading, GamePhase.Ready, GamePhase.Reveal, GamePhase.Round),
            playing,
        )
    }

    @Test
    fun ranksPlayersAndReportsResults() {
        val players = listOf(GameScore("a", 5), GameScore("b", 5), GameScore("c", 2))
        val final = GameState(GamePhase.Final, players = players)
        assertEquals(MatchResult.Tie, final.result)
        assertEquals(1, final.rank("b"))
        assertEquals(3, final.rank("c"))
        assertNull(final.rank("z"))
        assertEquals(
            MatchResult.Won("a"),
            final.copy(players = listOf(GameScore("a", 9)) + players.drop(1)).result,
        )
        assertEquals(
            MatchResult.NobodyScored,
            final.copy(players = listOf(GameScore("a", 0))).result,
        )
        assertEquals(MatchResult.NobodyScored, final.copy(players = emptyList()).result)
        assertEquals(MatchResult.Won("a"), final.copy(players = listOf(GameScore("a", 1))).result)
        assertNull(final.copy(phase = GamePhase.Reveal).result)
    }

    @Test
    fun limitsGuessesToTheHintWhileARoundIsOpen() {
        val round = GameState(GamePhase.Round, hint = "K__W")
        assertEquals("KEKW", round.limitedGuess("KEKWait"))
        assertEquals("KE", round.limitedGuess("KE"))
        assertEquals("😀😀", round.copy(hint = "__").limitedGuess("😀😀😀"))
        assertEquals("KEKWait", round.copy(phase = GamePhase.Reveal).limitedGuess("KEKWait"))
        assertEquals("KEKWait", round.copy(hint = null).limitedGuess("KEKWait"))
    }

    @Test
    fun easesTheBlurOverTheRound() {
        assertEquals(START_BLUR, roundBlur(20_000, 20_000))
        assertEquals(END_BLUR, roundBlur(0, 20_000))
        assertEquals(END_BLUR, roundBlur(-5, 20_000))
        assertEquals(START_BLUR, roundBlur(30_000, 20_000))
        assertEquals(END_BLUR, roundBlur(5, 0))
        assertEquals((START_BLUR + END_BLUR) / 2, roundBlur(10_000, 20_000))
        assertFalse(GameState(GamePhase.Lobby, roundMillis = -1).isValid)
        assertFalse(GameState(GamePhase.Lobby, rounds = -1).isValid)
    }

    @Test
    fun summarizesTheLocalPlayersMatch() {
        val players = listOf(GameScore("a", 5), GameScore("b", 2))
        val round =
            GameState(
                GamePhase.Round,
                round = 2,
                rounds = 5,
                players = players,
                remainingMillis = 9_000,
            )

        assertEquals(MatchProgress(2, 5, 9_000, 2, 2, 2), round.progress("b"))
        assertEquals(
            MatchProgress(2, 5, null, null, null, 2),
            round.copy(phase = GamePhase.Reveal).progress(null),
        )
        assertNull(round.copy(phase = GamePhase.Final).progress("a"))
    }
}
