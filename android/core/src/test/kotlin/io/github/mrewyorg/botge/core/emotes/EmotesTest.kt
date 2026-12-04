package io.github.mrewyorg.botge.core.emotes

import io.github.mrewyorg.botge.core.api.CatalogEmote
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class EmotesTest {
    private val animated =
        CatalogEmote(
            name = "PepeDance",
            source = "7TV",
            image = "/7tv-cdn/emote/$ID/2x.webp",
            preview = "/7tv-cdn/emote/$ID/4x.webp",
            isAnimated = true,
            tags = listOf("pepe", "dance"),
            isAdded = true,
            sevenTvId = ID,
        )
    private val still =
        CatalogEmote("KEKW", "7TV", "/7tv-cdn/emote/x/2x.png", isAnimated = false, isOverlay = true)

    @Test
    fun validatesSevenTvIds() {
        assertTrue(SevenTvId.isValid(ID))
        assertTrue(SevenTvId.isValid("60ae958e229664e8667aea38"))
        assertFalse(SevenTvId.isValid("60ae958e229664e8667aeaZZ"))
        assertFalse(SevenTvId.isValid("01ARZ3NDEKTSV4RRFFQ69G5FA-"))
        assertFalse(SevenTvId.isValid("01ARZ3NDEKTSV4RRFFQ69G5FAVé"))
        assertFalse(SevenTvId.isValid("short"))
    }

    @Test
    fun mapsOnlySafeSevenTvPaths() {
        assertEquals(
            "https://cdn.7tv.app/emote/a/2x.webp",
            EmoteImageUrl.url("/7tv-cdn/emote/a/2x.webp"),
        )
        assertNull(EmoteImageUrl.url("/7tv-cdn/"))
        assertNull(EmoteImageUrl.url("/7tv-cdn/emote/../x"))
        assertNull(EmoteImageUrl.url("/7tv-cdn/emote\\x"))
        assertNull(EmoteImageUrl.url("/7tv-cdn/emote/a/2x.AVIF?x=1"))
        assertNull(EmoteImageUrl.url("https://evil.example/x.png"))
        assertNull(EmoteImageUrl.url("/bttv-cdn/emote/a/2x.webp"))
    }

    @Test
    fun picksTileAndPreviewImages() {
        assertEquals("https://cdn.7tv.app/emote/$ID/4x.webp", EmoteImageUrl.preview(animated))
        assertEquals("https://cdn.7tv.app/emote/x/2x.png", EmoteImageUrl.preview(still))
        assertEquals("https://7tv.app/emotes/$ID", EmoteLink.url(animated))
        assertEquals("https://cdn.7tv.app/emote/x/2x.png", EmoteLink.url(still))
    }

    @Test
    fun filtersBySearchMotionOverlayAddedAndTags() {
        val emotes = listOf(animated, still)

        fun names(filter: EmoteFilter) = emotes.filter(filter::matches).map(CatalogEmote::name)

        assertEquals(listOf("PepeDance", "KEKW"), names(EmoteFilter()))
        assertEquals(listOf("KEKW"), names(EmoteFilter(query = "  kek ")))
        assertEquals(listOf("PepeDance"), names(EmoteFilter(motion = MotionFilter.Animated)))
        assertEquals(listOf("KEKW"), names(EmoteFilter(motion = MotionFilter.Static)))
        assertEquals(listOf("KEKW"), names(EmoteFilter(overlay = OverlayFilter.Overlaying)))
        assertEquals(listOf("PepeDance"), names(EmoteFilter(overlay = OverlayFilter.Regular)))
        assertEquals(listOf("PepeDance"), names(EmoteFilter(showsOnlyAdded = true)))
        assertEquals(listOf("PepeDance"), names(EmoteFilter(tags = "PEPE, dan,")))
        assertEquals(listOf("KEKW"), names(EmoteFilter(tags = "overlay")))
        assertEquals(emptyList(), names(EmoteFilter(tags = "pepe,overlay")))
    }

    @Test
    fun countsActiveFiltersAndLimitsTagTerms() {
        assertEquals(0, EmoteFilter(query = "x").activeCount)
        val all =
            EmoteFilter(
                motion = MotionFilter.Static,
                overlay = OverlayFilter.Regular,
                showsOnlyAdded = true,
                tags = (1..20).joinToString(","),
            )
        assertEquals(4, all.activeCount)
        assertEquals(EmoteFilter.MAX_TAG_TERMS, all.tagTerms.size)
    }

    private companion object {
        const val ID = "01ARZ3NDEKTSV4RRFFQ69G5FAV"
    }
}
