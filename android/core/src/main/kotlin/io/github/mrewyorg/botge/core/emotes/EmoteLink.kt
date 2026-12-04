package io.github.mrewyorg.botge.core.emotes

import io.github.mrewyorg.botge.core.api.CatalogEmote

/** The public web page of an emote, for sharing. */
public object EmoteLink {
    /**
     * The 7TV page by ID, with the CDN image as a fallback.
     *
     * @param emote A catalog or discovered emote.
     * @return The page URL, or the allowlisted image URL when the ID is unavailable.
     */
    public fun url(emote: CatalogEmote): String? {
        val id = emote.sevenTvId
        return if (id != null && SevenTvId.isValid(id)) {
            "https://7tv.app/emotes/$id"
        } else {
            EmoteImageUrl.tile(emote)
        }
    }
}
