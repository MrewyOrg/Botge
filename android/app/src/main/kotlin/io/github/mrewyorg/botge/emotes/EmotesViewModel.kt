package io.github.mrewyorg.botge.emotes

import androidx.lifecycle.ViewModel
import androidx.lifecycle.viewModelScope
import io.github.mrewyorg.botge.app.ServerStatus
import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.BotgeApi
import io.github.mrewyorg.botge.core.api.CatalogEmote
import io.github.mrewyorg.botge.core.api.EmoteAction
import io.github.mrewyorg.botge.core.api.MAX_BATCH
import io.github.mrewyorg.botge.core.api.addEmote
import io.github.mrewyorg.botge.core.api.catalog
import io.github.mrewyorg.botge.core.api.changeEmotes
import io.github.mrewyorg.botge.core.api.removeEmote
import io.github.mrewyorg.botge.core.discovery.SevenTvDiscovery
import io.github.mrewyorg.botge.core.emotes.EmoteFilter
import kotlinx.coroutines.Job
import kotlinx.coroutines.delay
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asStateFlow
import kotlinx.coroutines.flow.update
import kotlinx.coroutines.launch

/**
 * Loads one server's catalog and the 7TV rankings, and adds and removes emotes.
 *
 * @param api Calls Botge.
 * @param discovery Browses 7TV.
 * @param guildId The Discord server ID.
 * @param onSignedOut Logs out when Discord no longer accepts the login.
 * @param status Announces catalog restores, after which the catalog loads again.
 */
class EmotesViewModel(
    private val api: BotgeApi,
    discovery: SevenTvDiscovery,
    private val guildId: String,
    private val onSignedOut: () -> Unit,
    status: ServerStatus = ServerStatus(),
) : ViewModel() {
    private val state = MutableStateFlow(EmotesUiState())
    private var searchJob: Job? = null
    private var catalogJob: Job? = null

    /** What the emotes screen shows. */
    val uiState: StateFlow<EmotesUiState> = state.asStateFlow()

    /** Pages through the 7TV rankings; the grid asks it for more as it scrolls. */
    val pages: DiscoveryPager = DiscoveryPager(state, viewModelScope, discovery)

    init {
        reloadCatalog()
        viewModelScope.launch {
            status.catalogRestores.collect { reloadCatalog() }
        }
    }

    /**
     * Shows the server's catalog or a ranking, loading the ranking's first page when needed.
     *
     * @param source What to show.
     */
    fun selectSource(source: EmotesSource) {
        searchJob?.cancel()
        state.update { it.copy(source = source, isSelecting = false, selectedIds = emptyList()) }
        val mode = source.mode
        if (mode != null && state.value.discoveries[mode]?.filter != state.value.filter) {
            pages.reload(mode)
        }
    }

    /**
     * Changes the current source's search and filters.
     *
     * The catalog filters at once; a ranking searches 7TV again after typing pauses.
     *
     * @param filter The new search and filters.
     */
    fun updateFilter(filter: EmoteFilter) {
        val previous = state.value.filter
        state.update { it.copy(filters = it.filters + (it.source to filter)) }
        val mode = state.value.source.mode ?: return
        searchJob?.cancel()
        searchJob =
            viewModelScope.launch {
                if (filter.searchText != previous.searchText) {
                    delay(SEARCH_DELAY_MILLIS)
                }
                pages.reload(mode)
            }
    }

    /** Reloads the catalog and, for a ranking, its first page. */
    fun refresh() {
        reloadCatalog()
        state.value.source.mode
            ?.let(pages::reload)
    }

    /** Loads the catalog or the ranking page that failed. */
    fun retry() {
        if (state.value.catalogFailure != null) {
            reloadCatalog()
        }
        pages.retry()
    }

    /**
     * Adds a 7TV emote to the server or removes an individually added one.
     *
     * @param emote An emote the member can add or remove.
     * @param action Whether to add or remove it.
     */
    fun change(
        emote: CatalogEmote,
        action: EmoteAction,
    ) {
        val id = emote.sevenTvId ?: return
        save {
            val message =
                when (action) {
                    EmoteAction.Add -> api.addEmote(guildId, id)
                    EmoteAction.Remove -> api.removeEmote(guildId, id)
                }
            EmotesMessage.Saved(message)
        }
    }

    /**
     * Starts or stops picking emotes for a batch change; either way the picks start empty.
     *
     * @param isSelecting Whether taps should pick emotes.
     */
    fun setSelecting(isSelecting: Boolean) {
        state.update { it.copy(isSelecting = isSelecting, selectedIds = emptyList()) }
    }

    /**
     * Picks or unpicks an emote, up to [MAX_BATCH].
     *
     * @param emote A grid emote that [canSelect] allows.
     */
    fun toggleSelection(emote: CatalogEmote) {
        val id = emote.sevenTvId ?: return
        state.update {
            when {
                id in it.selectedIds -> it.copy(selectedIds = it.selectedIds - id)
                it.selectedIds.size >= MAX_BATCH -> it.copy(message = EmotesMessage.SelectionFull)
                else -> it.copy(selectedIds = it.selectedIds + id)
            }
        }
    }

    /**
     * Removes the picked catalog emotes or adds the picked ranking emotes.
     *
     * Emotes that fail stay picked so they can be retried.
     */
    fun applySelection() {
        val current = state.value
        val ids = current.selectedIds
        if (ids.isEmpty()) {
            return
        }
        val isRemoval = current.source == EmotesSource.Server
        val action = if (isRemoval) EmoteAction.Remove else EmoteAction.Add
        save {
            val failures = api.changeEmotes(guildId, action, ids).filterNot { it.succeeded }
            state.update {
                it.copy(
                    selectedIds = failures.map { failure -> failure.emoteId },
                    isSelecting = failures.isNotEmpty(),
                )
            }
            failures.firstOrNull()?.let {
                EmotesMessage.BatchFailed(failures.size, ids.size, it.message)
            } ?: EmotesMessage.BatchSaved(ids.size, isRemoval)
        }
    }

    /** Forgets the note the screen has shown. */
    fun messageShown() {
        state.update { it.copy(message = null) }
    }

    private fun save(operation: suspend () -> EmotesMessage) {
        if (state.value.isSaving) {
            return
        }
        state.update { it.copy(isSaving = true) }
        viewModelScope.launch {
            val message =
                try {
                    operation()
                } catch (_: ApiError.SignedOut) {
                    onSignedOut()
                    null
                } catch (failure: ApiError) {
                    EmotesMessage.Failed(failure)
                }
            state.update { it.copy(isSaving = false, message = message) }
            if (message !is EmotesMessage.Failed) {
                reloadCatalog()
            }
        }
    }

    /**
     * Loads the catalog, replacing a load that is still running: that one may have started before a
     * change was saved, so its answer could be out of date.
     */
    private fun reloadCatalog() {
        catalogJob?.cancel()
        state.update { it.copy(isLoadingCatalog = true) }
        catalogJob =
            viewModelScope.launch {
                try {
                    val catalog = api.catalog(guildId)
                    state.update {
                        it.copy(catalog = catalog, catalogFailure = null, isLoadingCatalog = false)
                    }
                } catch (_: ApiError.SignedOut) {
                    state.update { it.copy(isLoadingCatalog = false) }
                    onSignedOut()
                } catch (failure: ApiError) {
                    state.update { it.copy(catalogFailure = failure, isLoadingCatalog = false) }
                }
            }
    }

    private companion object {
        /** How long typing pauses before a ranking searches 7TV. */
        const val SEARCH_DELAY_MILLIS = 350L
    }
}
