package io.github.mrewyorg.botge.history

import androidx.lifecycle.ViewModel
import androidx.lifecycle.viewModelScope
import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.BotgeApi
import io.github.mrewyorg.botge.core.api.CatalogRestorePreview
import io.github.mrewyorg.botge.core.api.catalogHistory
import io.github.mrewyorg.botge.core.api.previewCatalogRestore
import io.github.mrewyorg.botge.core.api.restoreCatalog
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asStateFlow
import kotlinx.coroutines.launch

/**
 * Lists a server's catalog revisions and restores one after the administrator reviews it.
 *
 * @param api Calls Botge.
 * @param guildId The Discord server ID.
 * @param onRestored Reloads the catalog after a restore.
 * @param onSignedOut Logs out when Discord no longer accepts the login.
 */
class CatalogHistoryViewModel(
    private val api: BotgeApi,
    private val guildId: String,
    private val onRestored: () -> Unit,
    private val onSignedOut: () -> Unit,
) : ViewModel() {
    private val state = MutableStateFlow(CatalogHistoryUiState())

    /** What the history shows. */
    val uiState: StateFlow<CatalogHistoryUiState> = state.asStateFlow()

    init {
        refresh()
    }

    /** Reloads the revisions. */
    fun refresh() {
        run { it.copy(history = api.catalogHistory(guildId)) }
    }

    /**
     * Shows what restoring [revision] would change.
     *
     * @param revision An older revision.
     */
    fun preview(revision: Long) {
        run { it.copy(preview = api.previewCatalogRestore(guildId, revision)) }
    }

    /**
     * Restores the reviewed preview, then reloads the catalog and the revisions.
     *
     * @param preview The preview the administrator confirmed.
     */
    fun restore(preview: CatalogRestorePreview) {
        run { current ->
            val revision = api.restoreCatalog(guildId, preview)
            onRestored()
            val restored = current.copy(restoredRevision = revision)
            try {
                restored.copy(history = api.catalogHistory(guildId))
            } catch (_: ApiError) {
                // The restore is saved; the next refresh reports why the history is missing.
                restored.copy(history = null, needsReload = true)
            }
        }
    }

    private fun run(operation: suspend (CatalogHistoryUiState) -> CatalogHistoryUiState) {
        if (state.value.isBusy) {
            return
        }
        val cleared =
            state.value.copy(
                isBusy = true,
                preview = null,
                failure = null,
                restoredRevision = null,
                needsReload = false,
            )
        state.value = cleared
        viewModelScope.launch {
            state.value =
                try {
                    operation(cleared).copy(isBusy = false)
                } catch (_: ApiError.SignedOut) {
                    onSignedOut()
                    cleared.copy(isBusy = false)
                } catch (failure: ApiError) {
                    cleared.copy(isBusy = false, failure = failure)
                }
        }
    }
}
