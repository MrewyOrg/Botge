package io.github.mrewyorg.botge.core.internal

import io.github.mrewyorg.botge.core.api.CatalogEmote
import io.github.mrewyorg.botge.core.discovery.DiscoveryMode
import io.github.mrewyorg.botge.core.discovery.DiscoveryPage
import io.github.mrewyorg.botge.core.emotes.EmoteFilter
import io.github.mrewyorg.botge.core.emotes.MotionFilter
import io.github.mrewyorg.botge.core.emotes.OverlayFilter
import uniffi.botge_client_uniffi.discoveryEmoteToCatalog
import uniffi.botge_client_uniffi.DiscoveryEmote as FfiDiscoveryEmote
import uniffi.botge_client_uniffi.DiscoveryMode as FfiDiscoveryMode
import uniffi.botge_client_uniffi.DiscoveryPage as FfiDiscoveryPage
import uniffi.botge_client_uniffi.EmoteFilter as FfiEmoteFilter
import uniffi.botge_client_uniffi.MotionFilter as FfiMotionFilter
import uniffi.botge_client_uniffi.OverlayFilter as FfiOverlayFilter

internal fun DiscoveryMode.toFfi(): FfiDiscoveryMode =
    when (this) {
        DiscoveryMode.Trending -> FfiDiscoveryMode.TRENDING
        DiscoveryMode.Top -> FfiDiscoveryMode.TOP
    }

internal fun MotionFilter.toFfi(): FfiMotionFilter =
    when (this) {
        MotionFilter.Any -> FfiMotionFilter.ANY
        MotionFilter.Animated -> FfiMotionFilter.ANIMATED
        MotionFilter.Static -> FfiMotionFilter.STATIC
    }

internal fun OverlayFilter.toFfi(): FfiOverlayFilter =
    when (this) {
        OverlayFilter.Any -> FfiOverlayFilter.ANY
        OverlayFilter.Overlaying -> FfiOverlayFilter.OVERLAYING
        OverlayFilter.Regular -> FfiOverlayFilter.REGULAR
    }

internal fun EmoteFilter.toFfi(): FfiEmoteFilter =
    FfiEmoteFilter(
        query = query,
        tagsInput = tags,
        motion = motion.toFfi(),
        overlay = overlay.toFfi(),
        addedOnly = showsOnlyAdded,
        includeSyntheticTags = true,
        maxTagTerms = EmoteFilter.MAX_TAG_TERMS.toUInt(),
    )

internal fun FfiDiscoveryEmote.toCoreCatalogEmote(): CatalogEmote =
    discoveryEmoteToCatalog(this).toCore()

internal fun FfiDiscoveryPage.toCore(): DiscoveryPage =
    DiscoveryPage(
        emotes = emotes.map { it.toCoreCatalogEmote() },
        pageCount = pageCount.toInt(),
    )
