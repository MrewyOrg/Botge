package io.github.mrewyorg.botge.core.discovery

import io.github.mrewyorg.botge.core.api.CatalogEmote

/**
 * One page of 7TV discovery results.
 *
 * @property emotes Public, listed, non-NSFW emotes, as catalog entries without server state.
 * @property pageCount The number of pages 7TV reports for this query.
 */
public data class DiscoveryPage(
    val emotes: List<CatalogEmote>,
    val pageCount: Int,
)
