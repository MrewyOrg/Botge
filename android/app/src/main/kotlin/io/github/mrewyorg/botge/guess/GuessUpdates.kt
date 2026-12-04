package io.github.mrewyorg.botge.guess

import io.github.mrewyorg.botge.core.game.GameMessage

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
            copy(wrongGuesses = wrongGuesses + 1)
        }

        is GameMessage.State -> {
            val next = message.state
            copy(
                connection = GuessConnection.Connected,
                game = next,
                receivedAt = receivedAt,
                imageUrl = next.image?.let(imageUrl),
                guess = if (next.round != game?.round) "" else guess,
            )
        }
    }
