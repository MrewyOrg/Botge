package io.github.mrewyorg.botge.core.discovery

import io.github.mrewyorg.botge.core.api.CatalogEmote
import io.github.mrewyorg.botge.core.emotes.EmoteFilter
import io.github.mrewyorg.botge.core.internal.toCoreCatalogEmote
import io.github.mrewyorg.botge.core.internal.toFfi
import uniffi.botge_client_uniffi.DiscoveryCacheHandle
import uniffi.botge_client_uniffi.DiscoveryEmote
import uniffi.botge_client_uniffi.DiscoveryPage as FfiDiscoveryPage

/**
 * Ticket-fenced, TTL-bounded cache for 7TV discovery rankings backed by `botge-client-core`.
 *
 * @param ttlSeconds Lifetime of cached entries in seconds.
 * @param maxEntries Maximum number of distinct query keys retained.
 */
public class DiscoveryCache(
    ttlSeconds: Long = DEFAULT_TTL_SECONDS,
    maxEntries: Int = DEFAULT_MAX_ENTRIES,
) : AutoCloseable {
    private val handle =
        DiscoveryCacheHandle(
            ttlSecs = ttlSeconds.coerceAtLeast(0L).toULong(),
            maxEntries = maxEntries.coerceAtLeast(1).toUInt(),
        )

    /** The current monotonic request ticket. */
    public val ticket: Long
        get() = handle.ticket().toLong()

    /** The active discovery emotes currently displayed. */
    public val activeEmotes: List<CatalogEmote>
        get() = handle.activeEmotes().map { it.toCoreCatalogEmote() }

    /** The active 1-based page number (`0` before any load). */
    public val activePage: Int
        get() = handle.activePage().toInt()

    /** Whether another page is available after [activePage]. */
    public val hasMore: Boolean
        get() = handle.hasMore()

    /**
     * Advances and returns a new monotonic request ticket.
     *
     * @return The new ticket.
     */
    public fun beginRequest(): Long = handle.beginRequest().toLong()

    /** Clears all cached discovery entries. */
    public fun clear() {
        handle.clear()
    }

    /**
     * Looks up a fresh cached entry for ([mode], [filter]) at [nowSeconds].
     *
     * @param mode The ranking mode.
     * @param filter The active search and filters.
     * @param nowSeconds Current Unix timestamp in seconds.
     * @return Cached emotes when fresh, or `null` on a miss or expiration.
     */
    public fun tryApplyCached(
        mode: DiscoveryMode,
        filter: EmoteFilter,
        nowSeconds: Long,
    ): List<CatalogEmote>? =
        handle
            .tryApplyCached(mode.toFfi(), filter.toFfi(), nowSeconds.coerceAtLeast(0L).toULong())
            ?.map { it.toCoreCatalogEmote() }

    /**
     * Applies a fetched [page] when [ticket] matches, updating cache and returning merged emotes.
     *
     * @param ticket Ticket returned by [beginRequest].
     * @param mode The ranking mode.
     * @param filter The active search and filters.
     * @param pageNumber One-based page index.
     * @param page The fetched discovery page.
     * @param nowSeconds Current Unix timestamp in seconds.
     * @return Merged emotes when [ticket] is current, or `null` when stale.
     */
    public fun applyPage(
        ticket: Long,
        mode: DiscoveryMode,
        filter: EmoteFilter,
        pageNumber: Int,
        page: DiscoveryPage,
        nowSeconds: Long,
    ): List<CatalogEmote>? {
        val ffiEmotes =
            page.emotes.mapNotNull { emote ->
                emote.sevenTvId?.let { id ->
                    DiscoveryEmote(
                        id = id,
                        name = emote.name,
                        image = emote.image,
                        preview = emote.preview,
                        animated = emote.isAnimated,
                        overlay = emote.isOverlay,
                        tags = emote.tags,
                    )
                }
            }
        val ffiPage =
            FfiDiscoveryPage(
                pageCount = page.pageCount.coerceAtLeast(0).toUInt(),
                emotes = ffiEmotes,
            )
        val merged =
            handle.applyPage(
                ticket = ticket.coerceAtLeast(0L).toULong(),
                mode = mode.toFfi(),
                filter = filter.toFfi(),
                pageNum = pageNumber.coerceAtLeast(1).toUInt(),
                page = ffiPage,
                nowSecs = nowSeconds.coerceAtLeast(0L).toULong(),
            )
        return merged?.map { it.toCoreCatalogEmote() }
    }

    override fun close() {
        handle.close()
    }

    /** Default cache bounds matching the Activity. */
    public companion object {
        /** Default TTL in seconds. */
        public const val DEFAULT_TTL_SECONDS: Long = 120L

        /** Default maximum distinct query entries. */
        public const val DEFAULT_MAX_ENTRIES: Int = 32
    }
}
