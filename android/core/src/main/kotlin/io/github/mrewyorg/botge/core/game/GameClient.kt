package io.github.mrewyorg.botge.core.game

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.BotgeApi
import uniffi.botge_client_uniffi.JoinGameRequest
import uniffi.botge_client_uniffi.encodeJoinGameRequest
import uniffi.botge_client_uniffi.isValidGameImageToken
import uniffi.botge_client_uniffi.parseGameTicket
import uniffi.botge_client_uniffi.socketWsUrl
import java.io.IOException

/**
 * Joins Guess rooms and resolves their round images.
 *
 * @param api Issues tickets and knows the deployment's URLs.
 * @param connector Opens WebSocket connections.
 */
public class GameClient(
    private val api: BotgeApi,
    private val connector: SocketConnector,
) {
    /**
     * Joins [room] in a server and returns the open connection; the room sends its state as soon
     * as it accepts the ticket.
     *
     * @param room The room to join.
     * @param guildId The Discord server ID.
     * @return The connection.
     * @throws ApiError when no ticket could be issued, and [ApiError.Network] when the connection
     *   cannot be opened.
     */
    public suspend fun join(
        room: GameRoomCode,
        guildId: String,
    ): GameConnection {
        val ticket =
            api.decodeCore {
                val body = encodeJoinGameRequest(JoinGameRequest(guildId, room.instanceId))
                parseGameTicket(api.postJson("game/join", body))
            }
        val socketUrl = api.decodeCore { socketWsUrl(api.baseUrl, "game/ws") }
        val socket = connector.connect(socketUrl)
        try {
            socket.send(GameParser.join(ticket.ticket))
        } catch (_: IOException) {
            socket.close()
            throw ApiError.Network
        }
        return GameConnection(ticket.userId, socket)
    }

    /**
     * The URL of a round image.
     *
     * @param token The state's image token.
     * @return The image URL, or `null` for a token with unexpected characters.
     */
    public fun imageUrl(token: String): String? =
        if (isValidGameImageToken(token)) "${api.baseUrl}/game/image/$token" else null
}
