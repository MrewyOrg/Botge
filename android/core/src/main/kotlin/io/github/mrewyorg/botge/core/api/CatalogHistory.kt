package io.github.mrewyorg.botge.core.api

import kotlinx.serialization.Serializable

/**
 * The retained history of one server's managed catalog, from `POST /catalog/history`.
 *
 * @property currentRevision The currently saved revision number.
 * @property revisions Retained revisions, newest first.
 */
@Serializable
public data class CatalogHistory(
    val currentRevision: Long,
    val revisions: List<CatalogRevision>,
)
