package io.github.mrewyorg.botge.emotes

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.CatalogEmote
import io.github.mrewyorg.botge.core.discovery.DiscoveryMode
import io.github.mrewyorg.botge.core.discovery.SevenTvDiscovery
import io.github.mrewyorg.botge.core.emotes.EmoteFilter
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.update
import kotlinx.coroutines.launch

/**
 * Pages through the 7TV rankings, a page at a time, for as many pages as 7TV reports.
 *
 * @param state The emotes screen state whose rankings this pager fills.
 * @param scope Runs the requests.
 * @param discovery Browses 7TV.
 */
class DiscoveryPager(
    private val state: MutableStateFlow<EmotesUiState>,
    private val scope: CoroutineScope,
    private val discovery: SevenTvDiscovery,
) {
    /**
     * Loads the current ranking's next page, if 7TV has one.
     *
     * The grid calls this whenever its end comes into view, so every page can load, not just the
     * first. A failed page waits for [retry].
     */
    fun loadMore() {
        val mode = state.value.source.mode ?: return
        val current = state.value.discoveries[mode]
        if (current == null) {
            reload(mode)
        } else if (current.failure == null) {
            loadPage(mode)
        }
    }

    /** Loads the current ranking's failed page again. */
    fun retry() {
        val mode = state.value.source.mode ?: return
        if (state.value.discoveries[mode]?.failure != null) {
            update(mode) { it.copy(failure = null) }
            loadPage(mode)
        }
    }

    /**
     * Replaces a ranking's pages with the first page for its current search.
     *
     * @param mode The ranking.
     */
    fun reload(mode: DiscoveryMode) {
        val source = EmotesSource.entries.first { it.mode == mode }
        val filter = state.value.filters[source] ?: EmoteFilter()
        state.update { it.copy(discoveries = it.discoveries + (mode to DiscoveryState(filter))) }
        loadPage(mode)
    }

    /**
     * Loads and appends a ranking's next page; an answer for an older search is dropped.
     *
     * @param mode The ranking.
     */
    private fun loadPage(mode: DiscoveryMode) {
        val requested = state.value.discoveries[mode]
        if (requested == null || requested.isLoading || !requested.hasMore) {
            return
        }
        val next = requested.page + 1
        update(mode) { it.copy(isLoading = true) }
        scope.launch {
            val change: (DiscoveryState) -> DiscoveryState =
                try {
                    val page = discovery.page(mode, next, requested.filter)
                    val appended = { current: DiscoveryState ->
                        current.copy(
                            emotes = (current.emotes + page.emotes).distinctBy(CatalogEmote::id),
                            page = next,
                            pageCount = page.pageCount,
                            isLoading = false,
                        )
                    }
                    appended
                } catch (failure: ApiError) {
                    { current -> current.copy(isLoading = false, failure = failure) }
                }
            var isStillShort = false
            update(mode) { current ->
                val isSameRequest =
                    current.filter == requested.filter && current.page == requested.page
                val updated = if (isSameRequest) change(current) else current
                // A page whose emotes were all seen before leaves the grid unchanged, so the grid
                // would not ask again; continue with the next page here.
                isStillShort =
                    isSameRequest &&
                    updated.failure == null &&
                    updated.emotes.size == current.emotes.size
                updated
            }
            if (isStillShort) {
                loadPage(mode)
            }
        }
    }

    private fun update(
        mode: DiscoveryMode,
        change: (DiscoveryState) -> DiscoveryState,
    ) {
        state.update { current ->
            val discovery = current.discoveries[mode]
            if (discovery == null) {
                current
            } else {
                current.copy(discoveries = current.discoveries + (mode to change(discovery)))
            }
        }
    }
}
