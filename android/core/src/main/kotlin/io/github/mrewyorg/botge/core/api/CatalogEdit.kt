package io.github.mrewyorg.botge.core.api

import kotlinx.serialization.Serializable

/**
 * The action that produced a revision.
 *
 * @property type `baseline`, `added`, `removed`, `settings` or `restored`; newer servers may add
 *   more.
 * @property revision The source revision of a restore.
 * @property name The emote name saved with an addition or removal.
 */
@Serializable
public data class CatalogEdit(
    val type: String,
    val revision: Long? = null,
    val name: String? = null,
)
