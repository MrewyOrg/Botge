package io.github.mrewyorg.botge.core.emotes

/** Overlay emotes, regular ones, or both. */
public enum class OverlayFilter {
    /** Every emote. */
    Any,

    /** Only emotes that draw over the previous one. */
    Overlaying,

    /** Only regular emotes. */
    Regular,
}
