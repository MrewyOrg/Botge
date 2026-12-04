package io.github.mrewyorg.botge.guess

import androidx.compose.runtime.Composable
import androidx.compose.ui.res.pluralStringResource
import androidx.compose.ui.res.stringResource
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.game.GamePhase
import io.github.mrewyorg.botge.core.game.GameState
import io.github.mrewyorg.botge.core.game.MatchResult
import io.github.mrewyorg.botge.core.game.result

/** Digits of a Discord ID shown for players without a name. */
private const val SHOWN_ID_DIGITS = 4

/**
 * How a player is named on screen: "You", or "Player" and the end of their ID, as in the
 * Activity; app rooms have no Discord participant names.
 *
 * @param id The player's Discord account ID.
 * @param player The local player's Discord account ID.
 * @return The display name.
 */
@Composable
fun playerName(
    id: String,
    player: String?,
): String =
    if (id == player) {
        stringResource(R.string.guess_you)
    } else {
        stringResource(R.string.guess_player, id.takeLast(SHOWN_ID_DIGITS))
    }

/**
 * The one-line status under the round image, in the Activity's words.
 *
 * @param game The room state.
 * @param player The local player's Discord account ID.
 * @param isLastGuessWrong Whether the player's last guess this round was wrong.
 * @return What is happening.
 */
@Composable
fun gameStatus(
    game: GameState,
    player: String?,
    isLastGuessWrong: Boolean = false,
): String =
    when (game.phase) {
        GamePhase.Lobby -> lobbyStatus(game)
        GamePhase.Loading -> stringResource(R.string.guess_status_loading)
        GamePhase.Ready -> stringResource(R.string.guess_status_ready)
        GamePhase.Round if isLastGuessWrong -> stringResource(R.string.guess_status_wrong)
        GamePhase.Round -> stringResource(R.string.guess_status_round)
        GamePhase.Reveal -> revealStatus(game, player)
        GamePhase.Final -> finalStatus(game, player)
    }

@Composable
private fun lobbyStatus(game: GameState): String =
    when {
        game.notice != null -> {
            game.notice.orEmpty()
        }

        game.players.size <= 1 -> {
            stringResource(R.string.guess_status_alone)
        }

        else -> {
            pluralStringResource(
                R.plurals.guess_status_players,
                game.players.size,
                game.players.size,
            )
        }
    }

@Composable
private fun revealStatus(
    game: GameState,
    player: String?,
): String {
    val name = game.answer.orEmpty()
    val winner = game.winner ?: return stringResource(R.string.guess_status_timeout, name)
    val points = game.points ?: 0
    return if (winner == player) {
        stringResource(R.string.guess_status_you_got_it, name, points)
    } else {
        stringResource(R.string.guess_status_got_it, playerName(winner, player), name, points)
    }
}

@Composable
private fun finalStatus(
    game: GameState,
    player: String?,
): String =
    when (val result = game.result) {
        is MatchResult.Won -> {
            if (result.player == player) {
                stringResource(R.string.guess_status_you_win)
            } else {
                stringResource(R.string.guess_status_wins, playerName(result.player, player))
            }
        }

        MatchResult.Tie -> {
            stringResource(R.string.guess_status_tie)
        }

        MatchResult.NobodyScored, null -> {
            stringResource(R.string.guess_status_nobody)
        }
    }
