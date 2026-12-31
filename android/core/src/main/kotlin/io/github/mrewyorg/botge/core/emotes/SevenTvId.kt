package io.github.mrewyorg.botge.core.emotes

import uniffi.botge_client_uniffi.isValidSeventvId
import uniffi.botge_client_uniffi.parseSeventvEmoteUrl

/** 7TV emote ID validation, matching the Activity and the bot. */
public object SevenTvId {
    /**
     * Whether [id] is a 24-digit hexadecimal or a 26-character alphanumeric 7TV ID.
     *
     * @param id The candidate ID.
     * @return Whether 7TV could have issued it.
     */
    public fun isValid(id: String): Boolean = isValidSeventvId(id)

    /**
     * Extracts a validated 7TV emote ID from a `https://7tv.app/emotes/<id>` URL.
     *
     * @param url The candidate 7TV emote URL.
     * @return The emote ID, or `null` when invalid.
     */
    public fun fromUrl(url: String): String? = parseSeventvEmoteUrl(url)
}
