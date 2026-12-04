package io.github.mrewyorg.botge.history

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.CatalogHistory
import io.github.mrewyorg.botge.core.api.CatalogRestorePreview

/**
 * What the catalog history shows.
 *
 * @property history The saved revisions, once loaded.
 * @property preview What restoring the chosen revision would change.
 * @property isBusy Whether a request is running.
 * @property failure Why the last request failed, if it did.
 * @property restoredRevision The revision the last restore saved, if one did.
 * @property needsReload Whether the history failed to reload after that restore.
 * @property isRestoreBlocked Whether the server settings have unsaved changes, which a restore
 *   could overwrite; restoring waits until they are saved or discarded.
 */
data class CatalogHistoryUiState(
    val history: CatalogHistory? = null,
    val preview: CatalogRestorePreview? = null,
    val isBusy: Boolean = false,
    val failure: ApiError? = null,
    val restoredRevision: Long? = null,
    val needsReload: Boolean = false,
    val isRestoreBlocked: Boolean = false,
)
