package io.github.mrewyorg.botge.history

import androidx.lifecycle.ViewModel
import androidx.lifecycle.viewModelScope
import io.github.mrewyorg.botge.app.ServerStatus
import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.BotgeApi
import io.github.mrewyorg.botge.core.api.CatalogRestorePreview
import io.github.mrewyorg.botge.core.api.catalogHistory
import io.github.mrewyorg.botge.core.api.previewCatalogRestore
import io.github.mrewyorg.botge.core.api.restoreCatalog
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asStateFlow
import kotlinx.coroutines.flow.update
import kotlinx.coroutines.launch

/**
 * Lists a server's catalog revisions and restores one after the administrator reviews it.
 *
 * A restore can change the server settings too, so it waits while they have unsaved changes, and
 * afterwards the emotes and the settings load again, as on iPhone.
 *
 * @param api Calls Botge.
 * @param guildId The Discord server ID.
 * @param onSignedOut Logs out when Discord no longer accepts the login.
 * @param status Tells whether the settings have unsaved changes, and hears about restores.
 */
class CatalogHistoryViewModel(
    private val api: BotgeApi,
    private val guildId: String,
    private val onSignedOut: () -> Unit,
    private val status: ServerStatus = ServerStatus(),
) : ViewModel() {
    private val state = MutableStateFlow(CatalogHistoryUiState())

    /** What the history shows. */
    val uiState: StateFlow<CatalogHistoryUiState> = state.asStateFlow()

    init {
        refresh()
        viewModelScope.launch {
            status.hasUnsavedSettings.collect { unsaved ->
                state.update { it.copy(isRestoreBlocked = unsaved) }
            }
        }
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
        if (state.value.isRestoreBlocked) {
            return
        }
        run { current ->
            val revision = api.restoreCatalog(guildId, preview)
            status.catalogRestored()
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
            val finished =
                try {
                    operation(cleared).copy(isBusy = false)
                } catch (_: ApiError.SignedOut) {
                    onSignedOut()
                    cleared.copy(isBusy = false)
                } catch (failure: ApiError) {
                    cleared.copy(isBusy = false, failure = failure)
                }
            // The settings may have changed meanwhile; keep their latest state.
            state.update { finished.copy(isRestoreBlocked = it.isRestoreBlocked) }
        }
    }
}
