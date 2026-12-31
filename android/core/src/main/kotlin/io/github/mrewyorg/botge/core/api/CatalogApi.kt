package io.github.mrewyorg.botge.core.api

import io.github.mrewyorg.botge.core.internal.decodeAddEmoteWithDefaults
import io.github.mrewyorg.botge.core.internal.decodeCatalogWithDefaults
import io.github.mrewyorg.botge.core.internal.decodeHistoryWithDefaults
import io.github.mrewyorg.botge.core.internal.decodeRemoveEmoteWithDefaults
import io.github.mrewyorg.botge.core.internal.toCore
import io.github.mrewyorg.botge.core.internal.toFfi
import uniffi.botge_client_uniffi.ChangeEmoteRequest
import uniffi.botge_client_uniffi.ChangeEmotesRequest
import uniffi.botge_client_uniffi.ConfirmRestoreRequest
import uniffi.botge_client_uniffi.GuildRequest
import uniffi.botge_client_uniffi.PreviewRevisionRequest
import uniffi.botge_client_uniffi.encodeChangeEmoteRequest
import uniffi.botge_client_uniffi.encodeChangeEmotesRequest
import uniffi.botge_client_uniffi.encodeConfirmRestoreRequest
import uniffi.botge_client_uniffi.encodeGuildRequest
import uniffi.botge_client_uniffi.encodePreviewRevisionRequest
import uniffi.botge_client_uniffi.parseCatalogPreview
import uniffi.botge_client_uniffi.parseEmoteChangesStrict
import uniffi.botge_client_uniffi.parseRestoredCatalogResponse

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
    decodeCore {
        val body = encodeGuildRequest(GuildRequest(guildId))
        decodeCatalogWithDefaults(postJson("catalog", body))
    }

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
): String =
    decodeCore {
        val body = encodeChangeEmoteRequest(ChangeEmoteRequest(guildId, sevenTvId))
        decodeAddEmoteWithDefaults(postJson("emotes", body)).message
    }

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
    decodeCore {
        val body = encodeChangeEmoteRequest(ChangeEmoteRequest(guildId, sevenTvId))
        decodeRemoveEmoteWithDefaults(postJson("emotes/remove", body)).message
    }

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
    return decodeCore {
        val body =
            encodeChangeEmotesRequest(ChangeEmotesRequest(guildId, action.toFfi(), sevenTvIds))
        parseEmoteChangesStrict(postJson("emotes/batch", body)).map { it.toCore() }
    }
}

/**
 * Lists saved catalog revisions; only server administrators may.
 *
 * @param guildId The Discord server ID.
 * @return The retained history.
 * @throws ApiError for denied or failed requests.
 */
public suspend fun BotgeApi.catalogHistory(guildId: String): CatalogHistory =
    decodeCore {
        val body = encodeGuildRequest(GuildRequest(guildId))
        decodeHistoryWithDefaults(postJson("catalog/history", body))
    }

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
    decodeCore {
        val body = encodePreviewRevisionRequest(PreviewRevisionRequest(guildId, revision.toULong()))
        parseCatalogPreview(postJson("catalog/history/preview", body)).toCore()
    }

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
    decodeCore {
        val body =
            encodeConfirmRestoreRequest(
                ConfirmRestoreRequest(
                    guildId = guildId,
                    revision = preview.targetRevision.toULong(),
                    expectedRevision = preview.currentRevision.toULong(),
                ),
            )
        parseRestoredCatalogResponse(postJson("catalog/history/restore", body))
            .currentRevision
            .toLong()
    }
