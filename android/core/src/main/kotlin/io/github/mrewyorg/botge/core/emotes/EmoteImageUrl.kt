package io.github.mrewyorg.botge.core.emotes

import io.github.mrewyorg.botge.core.api.CatalogEmote

/**
 * Maps catalog image paths such as `/7tv-cdn/emote/ID/2x.webp` to provider CDN URLs.
 *
 * The Activity loads these paths through Discord's URL mapping. The app requests the 7TV CDN
 * directly and accepts only that catalog prefix, never AVIF, which Android cannot always decode.
 */
public object EmoteImageUrl {
    /** The catalog prefix of 7TV images. */
    private const val SEVEN_TV_PREFIX = "/7tv-cdn/"

    /** The CDN serving 7TV images. */
    private const val SEVEN_TV_CDN = "https://cdn.7tv.app/"

    /** Path parts that could escape the CDN folder. */
    private val UNSAFE_PARTS = listOf("\\", "..")

    /**
     * Resolves a catalog path to its provider URL.
     *
     * @param path A catalog image path.
     * @return The URL, or `null` when the path is not allowlisted.
     */
    public fun url(path: String): String? {
        val rest = path.removePrefix(SEVEN_TV_PREFIX).takeIf { it != path && it.isNotEmpty() }
        val isSafe =
            rest != null &&
                UNSAFE_PARTS.none { it in rest } &&
                !rest.substringBefore('?').endsWith(".avif", ignoreCase = true)
        return if (isSafe) SEVEN_TV_CDN + rest else null
    }

    /**
     * The URL of the grid image.
     *
     * @param emote A catalog or discovered emote.
     * @return The URL, or `null` when its path is refused.
     */
    public fun tile(emote: CatalogEmote): String? = url(emote.image)

    /**
     * The URL of the largest image, for the preview.
     *
     * @param emote A catalog or discovered emote.
     * @return The URL, or `null` when its paths are refused.
     */
    public fun preview(emote: CatalogEmote): String? = emote.preview?.let(::url) ?: tile(emote)
}
