package io.github.mrewyorg.botge.core.discovery

import io.github.mrewyorg.botge.core.api.Catalog
import io.github.mrewyorg.botge.core.api.CatalogEmote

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
    val index = mutableMapOf<String, CatalogEmote>()
    for (emote in emotes) {
        emote.sevenTvId?.let { index.putIfAbsent(it, emote) }
    }
    return discovered.map { emote ->
        emote.sevenTvId?.let { id ->
            val known = index[id]
            emote.copy(
                isAdded = known?.isAdded ?: false,
                composeToken = known?.composeToken ?: "7tv:$id".takeIf { canComposeDiscovery },
            )
        } ?: emote
    }
}
