package io.github.mrewyorg.botge.core.api

/** The change a batch applies to every listed 7TV emote. */
public enum class EmoteAction(
    internal val wireName: String,
) {
    /** Add each emote to the server. */
    Add("add"),

    /** Remove each individually added emote. */
    Remove("remove"),
}
