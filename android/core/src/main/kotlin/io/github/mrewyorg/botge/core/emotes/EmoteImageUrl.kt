package io.github.mrewyorg.botge.core.emotes

import io.github.mrewyorg.botge.core.api.CatalogEmote
import uniffi.botge_client_uniffi.CdnUrlPolicy
import uniffi.botge_client_uniffi.resolveCdnImageUrl

/**
 * Maps catalog image paths such as `/7tv-cdn/emote/ID/2x.webp` to provider CDN URLs.
 *
 * The Activity loads these paths through Discord's URL mapping. The app requests the 7TV CDN
 * directly and accepts only that catalog prefix, never AVIF, which Android cannot always decode.
 */
public object EmoteImageUrl {
    /**
     * Resolves a catalog path to its provider URL.
     *
     * @param path A catalog image path.
     * @return The URL, or `null` when the path is not allowlisted.
     */
    public fun url(path: String): String? =
        if (path.substringBefore('?').endsWith(".avif", ignoreCase = true)) {
            null
        } else {
            resolveCdnImageUrl(path, CdnUrlPolicy.PRESERVE_EXTENSION, animated = false)
        }

    /**
     * Resolves a catalog path into a `.gif` or `.png` URL, rejecting `.avif` and unsafe paths.
     *
     * @param path A catalog image path.
     * @param isAnimated Whether the emote is animated.
     * @return The URL, or `null` when the path is not allowlisted.
     */
    public fun compatibleUrl(
        path: String,
        isAnimated: Boolean,
    ): String? = resolveCdnImageUrl(path, CdnUrlPolicy.FORCE_GIF_OR_PNG, animated = isAnimated)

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
