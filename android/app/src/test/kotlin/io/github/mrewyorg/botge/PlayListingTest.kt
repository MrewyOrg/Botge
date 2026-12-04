package io.github.mrewyorg.botge

import java.io.File
import kotlin.test.Test
import kotlin.test.assertTrue

/** The Play listing text stays within Google Play's limits. */
class PlayListingTest {
    private val listing = File("src/main/play/listings/en-US")

    private fun length(name: String): Int {
        val text = listing.resolve(name).readText().trimEnd()
        return text.codePointCount(0, text.length)
    }

    @Test
    fun fitsPlayLimits() {
        assertTrue(length("title.txt") in 1..TITLE_MAX)
        assertTrue(length("short-description.txt") in 1..SHORT_MAX)
        assertTrue(length("full-description.txt") in 1..FULL_MAX)
    }

    private companion object {
        const val TITLE_MAX = 30
        const val SHORT_MAX = 80
        const val FULL_MAX = 4_000
    }
}
