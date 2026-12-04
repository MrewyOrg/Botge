package io.github.mrewyorg.botge.core.api

import kotlinx.serialization.Serializable

/**
 * One entry in a server's catalog history.
 *
 * @property revision The revision number within this server.
 * @property recordedAt Unix seconds when the revision was recorded.
 * @property actorId The Discord user ID of whoever made the change, when known.
 * @property edit The change the server recorded.
 */
@Serializable
public data class CatalogRevision(
    val revision: Long,
    val recordedAt: Long,
    val actorId: String? = null,
    val edit: CatalogEdit,
)
