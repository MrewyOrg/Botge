package io.github.mrewyorg.botge.core.game

import io.github.mrewyorg.botge.core.api.ApiError
import java.io.IOException

/**
 * An open connection to a Guess room. Receive in one coroutine and send from another; closing ends
 * both.
 *
 * The room connection is wrapped after the join message was sent.
 *
 * @property userId The signed-in user's Discord account ID, as it appears in the scoreboard.
 */
public class GameConnection internal constructor(
    public val userId: String,
    private val socket: MessageSocket,
) {
    /**
     * Sends a command to the room.
     *
     * @param command The command; guesses longer than the server checks are not sent.
     * @throws ApiError.Network when the connection is closed.
     */
    public suspend fun send(command: GameCommand) {
        if (command is GameCommand.Guess && command.text.toByteArray().size > MAX_GUESS_BYTES) {
            return
        }
        try {
            socket.send(GameParser.command(command))
        } catch (_: IOException) {
            throw ApiError.Network
        }
    }

    /**
     * Waits for the next message the app understands, skipping unknown ones.
     *
     * @return The message.
     * @throws ApiError.Network when the connection ends.
     */
    public suspend fun receive(): GameMessage {
        while (true) {
            val text =
                try {
                    socket.receive()
                } catch (_: IOException) {
                    throw ApiError.Network
                }
            GameParser.message(text)?.let { return it }
        }
    }

    /** Closes the connection, which frees the player's place in the room. */
    public fun close() {
        socket.close()
    }
}
