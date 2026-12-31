package io.github.mrewyorg.botge.core.internal

import io.github.mrewyorg.botge.core.api.Catalog
import io.github.mrewyorg.botge.core.api.CatalogHistory
import io.github.mrewyorg.botge.core.api.SharedGuild
import kotlinx.serialization.SerializationException
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonElement
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import uniffi.botge_client_uniffi.AddEmoteResponse
import uniffi.botge_client_uniffi.BotgeCoreException
import uniffi.botge_client_uniffi.RemoveEmoteResponse
import uniffi.botge_client_uniffi.parseAddEmoteResponse
import uniffi.botge_client_uniffi.parseCatalogHistoryResponse
import uniffi.botge_client_uniffi.parseCatalogPage
import uniffi.botge_client_uniffi.parseGuildsResponse
import uniffi.botge_client_uniffi.parseRemoveEmoteResponse

internal fun decodeGuildsWithDefaults(raw: String): List<SharedGuild> =
    try {
        parseGuildsResponse(raw).guilds.map { it.toCore() }
    } catch (first: BotgeCoreException) {
        val patched = patchGuildsJson(raw) ?: throw first
        parseGuildsResponse(patched).guilds.map { it.toCore() }
    }

internal fun decodeCatalogWithDefaults(raw: String): Catalog =
    try {
        parseCatalogPage(raw).toCore()
    } catch (first: BotgeCoreException) {
        val patched = patchCatalogJson(raw) ?: throw first
        parseCatalogPage(patched).toCore()
    }

internal fun decodeAddEmoteWithDefaults(raw: String): AddEmoteResponse =
    try {
        parseAddEmoteResponse(raw)
    } catch (first: BotgeCoreException) {
        val patched = patchFlagJson(raw, "added") ?: throw first
        parseAddEmoteResponse(patched)
    }

internal fun decodeRemoveEmoteWithDefaults(raw: String): RemoveEmoteResponse =
    try {
        parseRemoveEmoteResponse(raw)
    } catch (first: BotgeCoreException) {
        val patched = patchFlagJson(raw, "removed") ?: throw first
        parseRemoveEmoteResponse(patched)
    }

internal fun decodeHistoryWithDefaults(raw: String): CatalogHistory =
    try {
        parseCatalogHistoryResponse(raw).toCore()
    } catch (first: BotgeCoreException) {
        val patched = patchHistoryJson(raw) ?: throw first
        parseCatalogHistoryResponse(patched).toCore()
    }

private fun parseObject(raw: String): JsonObject? =
    try {
        Json.parseToJsonElement(raw) as? JsonObject
    } catch (_: SerializationException) {
        null
    } catch (_: IllegalArgumentException) {
        null
    }

private fun patchGuildsJson(raw: String): String? {
    val root = parseObject(raw)
    val guilds = root?.get("guilds") as? JsonArray
    return if (root != null && guilds != null) {
        val patched =
            guilds.map { entry ->
                val obj = entry as? JsonObject
                if (obj != null && "administrator" !in obj) {
                    JsonObject(obj + ("administrator" to JsonPrimitive(false)))
                } else {
                    entry
                }
            }
        JsonObject(root + ("guilds" to JsonArray(patched))).toString()
    } else {
        null
    }
}

private fun patchCatalogJson(raw: String): String? {
    val root = parseObject(raw)
    return if (root != null && "emotes" in root) {
        val updated =
            root.toMutableMap().apply {
                putIfAbsent("message", JsonPrimitive(""))
                putIfAbsent("canManageEmotes", JsonPrimitive(false))
                putIfAbsent("canComposeDiscovery", JsonPrimitive(false))
            }
        JsonObject(updated).toString()
    } else {
        null
    }
}

private fun patchFlagJson(
    raw: String,
    flag: String,
): String? {
    val root = parseObject(raw)
    return if (root != null && "message" in root && flag !in root) {
        JsonObject(root + (flag to JsonPrimitive(true))).toString()
    } else {
        null
    }
}

private fun patchHistoryJson(raw: String): String? {
    val root = parseObject(raw)
    val revisions = root?.get("revisions") as? JsonArray
    return if (root != null && revisions != null) {
        JsonObject(
            root + ("revisions" to JsonArray(revisions.map(::patchHistoryRevision))),
        ).toString()
    } else {
        null
    }
}

private fun patchHistoryRevision(item: JsonElement): JsonElement {
    val rev = item as? JsonObject
    val edit = rev?.get("edit") as? JsonObject
    val type = (edit?.get("type") as? JsonPrimitive)?.content
    val needsEmoteId =
        edit != null && (type == "added" || type == "removed") && "emoteId" !in edit
    return if (rev != null && needsEmoteId) {
        JsonObject(rev + ("edit" to JsonObject(edit + ("emoteId" to JsonPrimitive("")))))
    } else {
        item
    }
}
