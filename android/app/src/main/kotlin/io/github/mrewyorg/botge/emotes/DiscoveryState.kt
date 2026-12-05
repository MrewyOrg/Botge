package io.github.mrewyorg.botge.emotes

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.CatalogEmote
import io.github.mrewyorg.botge.core.emotes.EmoteFilter

/**
 * The loaded pages of one 7TV ranking for one search.
 *
 * @property filter The search the pages answer.
 * @property emotes Every loaded emote, in ranking order, without repeats.
 * @property page The last loaded page, or 0 before the first.
 * @property pageCount The number of pages 7TV reports.
 * @property isLoading Whether a page is loading.
 * @property failure Why the last page failed, if it did.
 */
data class DiscoveryState(
    val filter: EmoteFilter,
    val emotes: List<CatalogEmote> = emptyList(),
    val page: Int = 0,
    val pageCount: Int = 0,
    val isLoading: Boolean = false,
    val failure: ApiError? = null,
) {
    /** Whether 7TV has pages after the last loaded one. */
    val hasMore: Boolean
        get() = page == 0 || page < pageCount
}
