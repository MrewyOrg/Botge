package io.github.mrewyorg.botge.core.game

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.BotgeApi
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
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
        val body =
            buildJsonObject {
                put("guildId", guildId)
                put("instanceId", room.instanceId)
            }
        val ticket = api.post("game/join", body, GameTicket.serializer())
        val socket = connector.connect(socketUrl(api.baseUrl))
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
    public fun imageUrl(token: String): String? {
        val isSafe = token.all { it in 'a'..'z' || it in 'A'..'Z' || it in '0'..'9' || it in "-_" }
        return if (token.isNotEmpty() && isSafe) "${api.baseUrl}/game/image/$token" else null
    }

    private fun socketUrl(baseUrl: String): String {
        val secure = baseUrl.startsWith(HTTPS)
        val host = if (secure) baseUrl.removePrefix(HTTPS) else baseUrl.removePrefix(HTTP)
        return (if (secure) "wss://" else "ws://") + host + "/game/ws"
    }

    private companion object {
        const val HTTPS = "https://"
        const val HTTP = "http://"
    }
}
