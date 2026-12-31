package io.github.mrewyorg.botge.core.discovery

import io.github.mrewyorg.botge.core.api.Catalog
import io.github.mrewyorg.botge.core.api.CatalogEmote
import io.github.mrewyorg.botge.core.internal.toCore
import io.github.mrewyorg.botge.core.internal.toFfi
import uniffi.botge_client_uniffi.DiscoveryEmote
import uniffi.botge_client_uniffi.resolveDiscoveryAgainstCatalog

/**
 * Applies the server's state to discovered emotes, indexing the catalog once.
 *
 * An emote the server already has keeps its compose token and shows as added when the server added
 * it individually. Others compose as `7tv:ID` when the server allows composing discovered emotes.
 *
 * @receiver The server's catalog.
 * @param discovered Entries from 7TV discovery.
 * @return The entries in the same order, with the server's added state and compose token.
 */
public fun Catalog.resolving(discovered: List<CatalogEmote>): List<CatalogEmote> {
    val ffiCatalog = emotes.map { it.toFfi() }
    val withIds =
        discovered.mapNotNull { emote ->
            emote.sevenTvId?.let { id ->
                DiscoveryEmote(
                    id = id,
                    name = emote.name,
                    image = emote.image,
                    preview = emote.preview,
                    animated = emote.isAnimated,
                    overlay = emote.isOverlay,
                    tags = emote.tags,
                )
            }
        }
    val resolved =
        resolveDiscoveryAgainstCatalog(withIds, ffiCatalog, canComposeDiscovery)
            .map { it.toCore() }
    var resolvedIndex = 0
    return discovered.map { emote ->
        if (emote.sevenTvId != null) resolved[resolvedIndex++] else emote
    }
}
