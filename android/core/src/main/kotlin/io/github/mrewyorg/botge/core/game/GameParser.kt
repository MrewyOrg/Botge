package io.github.mrewyorg.botge.core.game

import io.github.mrewyorg.botge.core.internal.toCore
import io.github.mrewyorg.botge.core.internal.toFfi
import kotlinx.serialization.SerializationException
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.JsonObject
import uniffi.botge_client_uniffi.BotgeCoreException
import uniffi.botge_client_uniffi.encodeGameCommand
import uniffi.botge_client_uniffi.parseGameMessage
import uniffi.botge_client_uniffi.GameCommand as FfiGameCommand

/** Reads room messages and writes commands, ignoring fields newer servers add. */
internal object GameParser {
    /**
     * Decodes one room message.
     *
     * @param text The message text.
     * @return The message, or `null` for one the app does not understand.
     */
    fun message(text: String): GameMessage? =
        try {
            parseGameMessage(text).toCore()
        } catch (_: BotgeCoreException) {
            deduplicateObject(text)?.let { normalized ->
                try {
                    parseGameMessage(normalized).toCore()
                } catch (_: BotgeCoreException) {
                    null
                }
            }
        }

    /**
     * The JSON text of a command.
     *
     * @param command The command.
     * @return The message text.
     */
    fun command(command: GameCommand): String = encodeGameCommand(command.toFfi())

    /**
     * The first message of a connection, presenting the ticket.
     *
     * @param ticket The one-use ticket.
     * @return The message text.
     */
    fun join(ticket: String): String = encodeGameCommand(FfiGameCommand.Join(ticket))

    private fun deduplicateObject(raw: String): String? =
        try {
            (Json.parseToJsonElement(raw) as? JsonObject)?.toString()
        } catch (_: SerializationException) {
            null
        } catch (_: IllegalArgumentException) {
            null
        }
}
