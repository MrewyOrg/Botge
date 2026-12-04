package io.github.mrewyorg.botge.core.api

import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable

/**
 * The answer to a restore.
 *
 * @property currentRevision The new current revision.
 */
@Serializable
internal data class CatalogRestoreResult(
    @SerialName("currentRevision") val currentRevision: Long,
)
