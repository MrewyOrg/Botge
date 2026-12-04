package io.github.mrewyorg.botge.guess

import io.github.mrewyorg.botge.core.game.GameMessage
import io.github.mrewyorg.botge.core.game.GamePhase

/**
 * The state after one room message.
 *
 * @param message The message.
 * @param receivedAt When it arrived, on the monotonic clock.
 * @param imageUrl Resolves a round image token.
 * @return The new state; a refusal marks the connection failed.
 */
internal fun GuessUiState.applying(
    message: GameMessage,
    receivedAt: Long,
    imageUrl: (String) -> String?,
): GuessUiState =
    when (message) {
        is GameMessage.Error -> {
            copy(connection = GuessConnection.Failed(roomMessage = message.message))
        }

        GameMessage.Wrong -> {
            copy(wrongGuesses = wrongGuesses + 1, isLastGuessWrong = true)
        }

        is GameMessage.State -> {
            val next = message.state
            val isNewRound = next.round != game?.round
            val isSameRound = !isNewRound && next.phase == GamePhase.Round
            copy(
                connection = GuessConnection.Connected,
                game = next,
                receivedAt = receivedAt,
                imageUrl = next.image?.let(imageUrl),
                guess = if (isNewRound) "" else guess,
                isLastGuessWrong = isLastGuessWrong && isSameRound,
            )
        }
    }
