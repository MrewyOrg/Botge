package io.github.mrewyorg.botge.core.api

import kotlinx.serialization.Serializable

/**
 * A server's emote catalog and what the signed-in member may do with it, from `POST /catalog`.
 *
 * @property emotes Every emote, in catalog precedence order.
 * @property canManageEmotes Whether the member may add and remove individual 7TV emotes.
 * @property canComposeDiscovery Whether `/emote-compose` accepts 7TV emotes the server lacks.
 */
@Serializable
public data class Catalog(
    val emotes: List<CatalogEmote>,
    val canManageEmotes: Boolean = false,
    val canComposeDiscovery: Boolean = false,
)
