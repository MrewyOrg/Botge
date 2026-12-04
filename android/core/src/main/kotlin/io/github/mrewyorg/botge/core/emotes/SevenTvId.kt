package io.github.mrewyorg.botge.core.emotes

/** 7TV emote ID validation, matching the Activity and the bot. */
public object SevenTvId {
    /** Characters in a legacy hexadecimal ID. */
    private const val LEGACY_LENGTH = 24

    /** Characters in a current alphanumeric ID. */
    private const val CURRENT_LENGTH = 26

    /**
     * Whether [id] is a 24-digit hexadecimal or a 26-character alphanumeric 7TV ID.
     *
     * @param id The candidate ID.
     * @return Whether 7TV could have issued it.
     */
    public fun isValid(id: String): Boolean =
        id.all { it in '0'..'9' || it in 'a'..'z' || it in 'A'..'Z' } &&
            when (id.length) {
                LEGACY_LENGTH -> id.all { it in '0'..'9' || it in 'a'..'f' || it in 'A'..'F' }
                CURRENT_LENGTH -> true
                else -> false
            }
}
