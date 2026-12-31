package io.github.mrewyorg.botge.core.emotes

import io.github.mrewyorg.botge.core.api.CatalogEmote
import io.github.mrewyorg.botge.core.internal.toFfi
import uniffi.botge_client_uniffi.filterMatchesEmote

/**
 * Search and filter settings for a catalog, matching the Activity's rules.
 *
 * @property query Text the emote name must contain, ignoring case.
 * @property motion Animated, still, or both.
 * @property overlay Overlay, regular, or both.
 * @property showsOnlyAdded Show only emotes the server added individually.
 * @property tags Comma-separated tag terms; every term must match one of an emote's tags.
 */
public data class EmoteFilter(
    val query: String = "",
    val motion: MotionFilter = MotionFilter.Any,
    val overlay: OverlayFilter = OverlayFilter.Any,
    val showsOnlyAdded: Boolean = false,
    val tags: String = "",
) {
    /** How many filters besides the search text are active, for the filter button badge. */
    val activeCount: Int
        get() =
            listOf(
                motion != MotionFilter.Any,
                overlay != OverlayFilter.Any,
                showsOnlyAdded,
                tagTerms.isNotEmpty(),
            ).count { it }

    /** The trimmed search text. */
    val searchText: String
        get() = query.trim()

    /** The lowercased tag terms, at most [MAX_TAG_TERMS]. */
    val tagTerms: List<String>
        get() =
            tags
                .lowercase()
                .split(',')
                .map(String::trim)
                .filter(String::isNotEmpty)
                .take(MAX_TAG_TERMS)

    /** Limits shared by every filter. */
    public companion object {
        /** Most tag terms one filter uses; later terms are ignored. */
        public const val MAX_TAG_TERMS: Int = 12
    }
}

/**
 * Whether [emote] passes every active filter.
 *
 * @receiver The filter.
 * @param emote A catalog emote.
 * @return Whether to show it.
 */
public fun EmoteFilter.matches(emote: CatalogEmote): Boolean =
    filterMatchesEmote(toFfi(), emote.toFfi())
