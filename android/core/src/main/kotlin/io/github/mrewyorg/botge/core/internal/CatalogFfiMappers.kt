package io.github.mrewyorg.botge.core.internal

import io.github.mrewyorg.botge.core.api.Catalog
import io.github.mrewyorg.botge.core.api.CatalogEdit
import io.github.mrewyorg.botge.core.api.CatalogEmote
import io.github.mrewyorg.botge.core.api.CatalogHistory
import io.github.mrewyorg.botge.core.api.CatalogRestorePreview
import io.github.mrewyorg.botge.core.api.CatalogRevision
import io.github.mrewyorg.botge.core.api.EmoteAction
import io.github.mrewyorg.botge.core.api.EmoteChange
import io.github.mrewyorg.botge.core.api.SharedGuild
import uniffi.botge_client_uniffi.CatalogEdit as FfiCatalogEdit
import uniffi.botge_client_uniffi.CatalogEmote as FfiCatalogEmote
import uniffi.botge_client_uniffi.CatalogHistoryResponse as FfiCatalogHistoryResponse
import uniffi.botge_client_uniffi.CatalogPage as FfiCatalogPage
import uniffi.botge_client_uniffi.CatalogPreview as FfiCatalogPreview
import uniffi.botge_client_uniffi.CatalogRevision as FfiCatalogRevision
import uniffi.botge_client_uniffi.EmoteAction as FfiEmoteAction
import uniffi.botge_client_uniffi.EmoteChange as FfiEmoteChange
import uniffi.botge_client_uniffi.SharedGuild as FfiSharedGuild

internal fun FfiSharedGuild.toCore(): SharedGuild =
    SharedGuild(
        id = id,
        name = name,
        icon = icon,
        isAdministrator = administrator,
    )

internal fun FfiCatalogEmote.toCore(): CatalogEmote =
    CatalogEmote(
        name = name,
        source = source,
        image = image,
        preview = preview,
        isAnimated = animated,
        isOverlay = overlaying,
        tags = tags,
        isAdded = added,
        composeToken = composeToken,
        sevenTvId = sevenTvId,
    )

internal fun CatalogEmote.toFfi(): FfiCatalogEmote =
    FfiCatalogEmote(
        name = name,
        source = source,
        image = image,
        preview = preview,
        animated = isAnimated,
        overlaying = isOverlay,
        tags = tags,
        added = isAdded,
        sevenTvId = sevenTvId,
        composeToken = composeToken,
    )

internal fun FfiCatalogPage.toCore(): Catalog =
    Catalog(
        emotes = emotes.map { it.toCore() },
        canManageEmotes = canManageEmotes,
        canComposeDiscovery = canComposeDiscovery,
    )

internal fun EmoteAction.toFfi(): FfiEmoteAction =
    when (this) {
        EmoteAction.Add -> FfiEmoteAction.ADD
        EmoteAction.Remove -> FfiEmoteAction.REMOVE
    }

internal fun FfiEmoteChange.toCore(): EmoteChange =
    EmoteChange(
        emoteId = emoteId,
        succeeded = ok,
        message = message,
    )

internal fun EmoteChange.toFfi(): FfiEmoteChange =
    FfiEmoteChange(
        emoteId = emoteId,
        ok = succeeded,
        message = message,
    )

internal fun FfiCatalogHistoryResponse.toCore(): CatalogHistory =
    CatalogHistory(
        currentRevision = currentRevision.toLong(),
        revisions = revisions.map { it.toCore() },
    )

internal fun FfiCatalogPreview.toCore(): CatalogRestorePreview =
    CatalogRestorePreview(
        currentRevision = currentRevision.toLong(),
        targetRevision = targetRevision.toLong(),
        added = added,
        removed = removed,
        updated = updated,
        orderChanged = orderChanged,
        currentSettings = currentSettings.toCore(),
        restoredSettings = restoredSettings.toCore(),
    )

private fun FfiCatalogRevision.toCore(): CatalogRevision =
    CatalogRevision(
        revision = revision.toLong(),
        recordedAt = recordedAt.toLong(),
        actorId = actorId,
        edit = edit.toCore(),
    )

private fun FfiCatalogEdit.toCore(): CatalogEdit =
    when (this) {
        FfiCatalogEdit.Baseline -> CatalogEdit(type = "baseline")
        is FfiCatalogEdit.Added -> CatalogEdit(type = "added", name = name)
        is FfiCatalogEdit.Removed -> CatalogEdit(type = "removed", name = name)
        FfiCatalogEdit.Settings -> CatalogEdit(type = "settings")
        is FfiCatalogEdit.Restored -> CatalogEdit(type = "restored", revision = revision.toLong())
        FfiCatalogEdit.Unknown -> CatalogEdit(type = "unknown")
    }
