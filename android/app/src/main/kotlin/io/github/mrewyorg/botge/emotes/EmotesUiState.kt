package io.github.mrewyorg.botge.emotes

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.Catalog
import io.github.mrewyorg.botge.core.api.CatalogEmote
import io.github.mrewyorg.botge.core.discovery.DiscoveryMode
import io.github.mrewyorg.botge.core.discovery.resolving
import io.github.mrewyorg.botge.core.emotes.EmoteFilter
import io.github.mrewyorg.botge.core.emotes.matches

/**
 * What the emotes screen shows.
 *
 * @property source The server's catalog or a 7TV ranking.
 * @property catalog The server's catalog, once loaded.
 * @property catalogFailure Why the catalog failed to load, if it did.
 * @property isLoadingCatalog Whether the catalog is loading.
 * @property filters The search and filters of each source.
 * @property discoveries The loaded pages of each ranking.
 * @property selectedIds The 7TV IDs chosen for a batch change, in the order they were picked.
 * @property isSelecting Whether taps pick emotes for a batch change instead of previewing them.
 * @property isSaving Whether a change is being saved.
 * @property message A note to show once.
 */
data class EmotesUiState(
    val source: EmotesSource = EmotesSource.Server,
    val catalog: Catalog? = null,
    val catalogFailure: ApiError? = null,
    val isLoadingCatalog: Boolean = false,
    val filters: Map<EmotesSource, EmoteFilter> = emptyMap(),
    val discoveries: Map<DiscoveryMode, DiscoveryState> = emptyMap(),
    val selectedIds: List<String> = emptyList(),
    val isSelecting: Boolean = false,
    val isSaving: Boolean = false,
    val message: EmotesMessage? = null,
) {
    /** The current source's search and filters. */
    val filter: EmoteFilter
        get() = filters[source] ?: EmoteFilter()

    /** The current ranking's pages, or `null` for the server's catalog. */
    val discovery: DiscoveryState?
        get() = source.mode?.let(discoveries::get)

    /** The emotes the grid shows: the filtered catalog, or the ranking with the server's state. */
    val emotes: List<CatalogEmote>
        get() {
            val discovered = discovery?.emotes
            return when {
                source == EmotesSource.Server -> catalog?.emotes.orEmpty().filter(filter::matches)
                catalog == null -> discovered.orEmpty()
                else -> catalog.resolving(discovered.orEmpty())
            }
        }

    /** Whether the member may add and remove emotes. */
    val canManage: Boolean
        get() = catalog?.canManageEmotes == true
}

/**
 * Whether [emote] can be added: the member manages emotes and the server lacks it.
 *
 * @receiver The screen state.
 * @param emote A catalog or discovered emote.
 * @return Whether to offer adding.
 */
fun EmotesUiState.canAdd(emote: CatalogEmote): Boolean =
    canManage && !emote.isAdded && emote.sevenTvId != null

/**
 * Whether [emote] can be removed: the member manages emotes and the server added it.
 *
 * @receiver The screen state.
 * @param emote A catalog or discovered emote.
 * @return Whether to offer removing.
 */
fun EmotesUiState.canRemove(emote: CatalogEmote): Boolean =
    canManage && emote.isAdded && emote.sevenTvId != null

/**
 * Whether [emote] can join a batch: removal in the catalog, addition in rankings.
 *
 * @receiver The screen state.
 * @param emote A grid emote.
 * @return Whether tapping it in selection mode picks it.
 */
fun EmotesUiState.canSelect(emote: CatalogEmote): Boolean =
    if (source == EmotesSource.Server) canRemove(emote) else canAdd(emote)
