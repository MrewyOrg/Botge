package io.github.mrewyorg.botge.core.game

import kotlinx.serialization.SerializationException
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put

/** Reads room messages and writes commands, ignoring fields newer servers add. */
internal object GameParser {
    private val json = Json { ignoreUnknownKeys = true }

    /**
     * Decodes one room message.
     *
     * @param text The message text.
     * @return The message, or `null` for one the app does not understand.
     */
    fun message(text: String): GameMessage? =
        try {
            val root = json.parseToJsonElement(text) as? JsonObject
            when (root?.string("type")) {
                "state" -> state(root)
                "wrong" -> GameMessage.Wrong
                "error" -> root.string("message")?.let(GameMessage::Error)
                else -> null
            }
        } catch (_: SerializationException) {
            null
        } catch (_: IllegalArgumentException) {
            null
        }

    /**
     * The JSON text of a command.
     *
     * @param command The command.
     * @return The message text.
     */
    fun command(command: GameCommand): String =
        when (command) {
            GameCommand.Start -> {
                buildJsonObject { put("type", "start") }
            }

            is GameCommand.Guess -> {
                buildJsonObject {
                    put("type", "guess")
                    put("text", command.text)
                }
            }
        }.toString()

    /**
     * The first message of a connection, presenting the ticket.
     *
     * @param ticket The one-use ticket.
     * @return The message text.
     */
    fun join(ticket: String): String =
        buildJsonObject {
            put("type", "join")
            put("ticket", ticket)
        }.toString()

    private fun state(root: JsonObject): GameMessage? {
        val body = root["state"] ?: return null
        val state = json.decodeFromJsonElement(GameState.serializer(), body)
        val remaining = state.remainingMillis?.coerceAtLeast(0)
        return state.takeIf { it.isValid }?.let {
            GameMessage.State(
                it.copy(remainingMillis = remaining),
            )
        }
    }

    private fun JsonObject.string(name: String): String? {
        val value = get(name) as? JsonPrimitive
        return if (value?.isString == true) value.content else null
    }
}
