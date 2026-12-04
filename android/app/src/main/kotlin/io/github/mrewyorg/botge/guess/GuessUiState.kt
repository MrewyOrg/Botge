package io.github.mrewyorg.botge.guess

import io.github.mrewyorg.botge.core.game.GamePhase
import io.github.mrewyorg.botge.core.game.GameRoomCode
import io.github.mrewyorg.botge.core.game.GameState
import io.github.mrewyorg.botge.core.game.MatchProgress
import io.github.mrewyorg.botge.core.game.progress

/**
 * What the Guess tab shows.
 *
 * @property room The open room, or `null` while choosing one.
 * @property connection Whether the room is reachable.
 * @property game The room's last state.
 * @property receivedAt When [game] arrived, on the device's monotonic clock in milliseconds.
 * @property player The signed-in user's Discord account ID.
 * @property imageUrl The round image, while the round or reveal shows one.
 * @property guess The guess being typed, at most as long as the hint.
 * @property wrongGuesses Counts wrong guesses, so the field can shake each time.
 * @property shownWrongGuesses How many wrong guesses the screen has shaken for, so a rotation or
 *   returning to the tab does not shake again.
 * @property isLastGuessWrong Whether the round's last guess was wrong, until the next guess or
 *   round, so the status says so.
 * @property asksNotificationPermission Whether the screen should ask, once per room, for permission
 *   to show the match notification.
 */
data class GuessUiState(
    val room: GameRoomCode? = null,
    val connection: GuessConnection = GuessConnection.Joining,
    val game: GameState? = null,
    val receivedAt: Long = 0,
    val player: String? = null,
    val imageUrl: String? = null,
    val guess: String = "",
    val wrongGuesses: Int = 0,
    val shownWrongGuesses: Int = 0,
    val isLastGuessWrong: Boolean = false,
    val asksNotificationPermission: Boolean = false,
)

/** Whether a wrong guess arrived that the screen has not shaken for yet. */
val GuessUiState.hasNewWrongGuess: Boolean
    get() = wrongGuesses > shownWrongGuesses

/** Whether a round is open for guesses. */
val GuessUiState.isGuessing: Boolean
    get() = connection == GuessConnection.Connected && game?.phase == GamePhase.Round

/** The match for the ongoing notification, while one is played over a live connection. */
val GuessUiState.progress: MatchProgress?
    get() = if (connection is GuessConnection.Failed) null else game?.progress(player)
