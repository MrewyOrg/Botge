package io.github.mrewyorg.botge.guess

import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import androidx.compose.ui.test.assertTextEquals
import androidx.compose.ui.test.junit4.v2.createComposeRule
import androidx.compose.ui.test.onNodeWithTag
import androidx.test.ext.junit.runners.AndroidJUnit4
import io.github.mrewyorg.botge.core.api.SharedGuild
import io.github.mrewyorg.botge.core.game.GamePhase
import io.github.mrewyorg.botge.core.game.GameRoomCode
import io.github.mrewyorg.botge.core.game.GameScore
import io.github.mrewyorg.botge.core.game.GameState
import org.junit.Rule
import org.junit.Test
import org.junit.runner.RunWith

/** The status line says what is happening in every phase, in the Activity's words. */
@RunWith(AndroidJUnit4::class)
class GuessTextTest {
    @get:Rule
    val compose = createComposeRule()

    @Test
    fun describesEveryPhase() {
        val players = listOf(GameScore("12345", 5), GameScore("42", 2))
        val lobby = GameState(GamePhase.Lobby, players = players.takeLast(1))
        val reveal =
            GameState(GamePhase.Reveal, round = 1, rounds = 5, players = players, answer = "KEKW")
        val final = GameState(GamePhase.Final, round = 5, rounds = 5, players = players)
        val statuses: List<Pair<GameState, String>> =
            listOf(
                lobby to "You are the only player here. Start whenever you like.",
                lobby.copy(notice = "Not enough emotes.") to "Not enough emotes.",
                GameState(GamePhase.Loading) to "Picking emotes…",
                GameState(GamePhase.Ready) to "Get ready…",
                reveal to "Time is up. It was KEKW.",
                reveal.copy(winner = "12345", points = 2) to "Player 2345 got it: KEKW (+2).",
                final to "Match over. Player 2345 wins.",
                final.copy(players = listOf(GameScore("42", 5), GameScore("7", 5))) to
                    "Match over. It’s a tie.",
                final.copy(players = listOf(GameScore("42", 0))) to "Match over. Nobody scored.",
            )
        var game by mutableStateOf(statuses.first().first)
        val room = requireNotNull(GameRoomCode.parse("K7QF2M"))
        compose.setContent {
            GuessRoomScreen(
                guild = SharedGuild("1", "Botge Lounge"),
                room = room,
                state = GuessUiState(room, GuessConnection.Connected, game, player = "42"),
                actions = GuessActions(),
            )
        }

        for ((state, text) in statuses) {
            game = state
            compose.onNodeWithTag("guess.status").assertTextEquals(text)
        }
    }
}
