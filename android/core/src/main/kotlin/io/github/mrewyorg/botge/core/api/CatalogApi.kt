package io.github.mrewyorg.botge.core.api

import kotlinx.serialization.builtins.ListSerializer
import kotlinx.serialization.json.JsonNull
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.add
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import kotlinx.serialization.json.putJsonArray

/** The request field naming the server. */
private const val GUILD_ID = "guildId"

/** Most emotes one batch request may change; the server enforces the same limit. */
public const val MAX_BATCH: Int = 12

/**
 * Loads a server's catalog and the member's emote permissions.
 *
 * @param guildId The Discord server ID.
 * @return The emotes and the member's permissions.
 * @throws ApiError for rejected, failed or malformed requests.
 */
public suspend fun BotgeApi.catalog(guildId: String): Catalog =
    post("catalog", guildBody(guildId), Catalog.serializer())

/**
 * Adds a 7TV emote to the server.
 *
 * @param guildId The Discord server ID.
 * @param sevenTvId The 7TV emote ID.
 * @return The server's confirmation.
 * @throws ApiError.Rejected for a name or ID conflict or a full list, and other [ApiError] cases
 *   for failed requests.
 */
public suspend fun BotgeApi.addEmote(
    guildId: String,
    sevenTvId: String,
): String = post("emotes", emoteBody(guildId, sevenTvId), MessageResponse.serializer()).message

/**
 * Removes an individually added 7TV emote from the server.
 *
 * @param guildId The Discord server ID.
 * @param sevenTvId The 7TV emote ID.
 * @return The server's confirmation.
 * @throws ApiError.NotFound when the server never added it, and other [ApiError] cases.
 */
public suspend fun BotgeApi.removeEmote(
    guildId: String,
    sevenTvId: String,
): String =
    post("emotes/remove", emoteBody(guildId, sevenTvId), MessageResponse.serializer()).message

/**
 * Applies [action] to up to [MAX_BATCH] distinct 7TV emotes; each item is saved independently.
 *
 * @param guildId The Discord server ID.
 * @param action The change to apply.
 * @param sevenTvIds Distinct 7TV emote IDs, at most [MAX_BATCH].
 * @return One result per ID, in request order.
 * @throws ApiError.Rejected for an empty, oversized or duplicated list, and other [ApiError] cases
 *   when the whole request fails.
 */
public suspend fun BotgeApi.changeEmotes(
    guildId: String,
    action: EmoteAction,
    sevenTvIds: List<String>,
): List<EmoteChange> {
    if (sevenTvIds.size !in 1..MAX_BATCH || sevenTvIds.toSet().size != sevenTvIds.size) {
        throw ApiError.Rejected("Choose between 1 and $MAX_BATCH different emotes.")
    }
    val body =
        buildJsonObject {
            put(GUILD_ID, guildId)
            put("action", action.wireName)
            putJsonArray("emoteIds") { sevenTvIds.forEach { add(it) } }
        }
    return post("emotes/batch", body, ListSerializer(EmoteChange.serializer()))
}

/**
 * Lists saved catalog revisions; only server administrators may.
 *
 * @param guildId The Discord server ID.
 * @return The retained history.
 * @throws ApiError for denied or failed requests.
 */
public suspend fun BotgeApi.catalogHistory(guildId: String): CatalogHistory =
    post("catalog/history", guildBody(guildId), CatalogHistory.serializer())

/**
 * Describes what restoring a saved revision would change.
 *
 * @param guildId The Discord server ID.
 * @param revision The selected older revision.
 * @return The changes, and the current revision needed to confirm them.
 * @throws ApiError when the request fails or the revision is gone.
 */
public suspend fun BotgeApi.previewCatalogRestore(
    guildId: String,
    revision: Long,
): CatalogRestorePreview =
    post(
        "catalog/history/preview",
        revisionBody(guildId, revision, expectedRevision = null),
        CatalogRestorePreview.serializer(),
    )

/**
 * Restores a previewed revision while the catalog is still at the preview's current revision.
 *
 * @param guildId The Discord server ID.
 * @param preview The preview the administrator confirmed.
 * @return The new current revision.
 * @throws ApiError when permission changed, the preview is stale or the request fails.
 */
public suspend fun BotgeApi.restoreCatalog(
    guildId: String,
    preview: CatalogRestorePreview,
): Long =
    post(
        "catalog/history/restore",
        revisionBody(guildId, preview.targetRevision, preview.currentRevision),
        CatalogRestoreResult.serializer(),
    ).currentRevision

private fun guildBody(guildId: String): JsonObject = buildJsonObject { put(GUILD_ID, guildId) }

private fun emoteBody(
    guildId: String,
    sevenTvId: String,
): JsonObject =
    buildJsonObject {
        put(GUILD_ID, guildId)
        put("emoteId", sevenTvId)
    }

private fun revisionBody(
    guildId: String,
    revision: Long,
    expectedRevision: Long?,
): JsonObject =
    buildJsonObject {
        put(GUILD_ID, guildId)
        put("revision", revision)
        put("expectedRevision", expectedRevision?.let(::JsonPrimitive) ?: JsonNull)
    }
