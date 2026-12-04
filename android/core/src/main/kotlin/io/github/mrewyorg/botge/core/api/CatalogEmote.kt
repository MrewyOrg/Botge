package io.github.mrewyorg.botge.core.api

import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable

/**
 * One emote in a server catalog, as `POST /catalog` serves it.
 *
 * @property name The name people type; unique per catalog only when [composeToken] is present.
 * @property source The provider that owns the emote, such as `7TV`.
 * @property image The catalog image path, such as `/7tv-cdn/emote/ID/2x.webp`.
 * @property preview A larger image path for the preview, when the provider publishes one.
 * @property isAnimated Whether the provider advertises an animation.
 * @property isOverlay Whether the emote draws over the preceding emote in a composition.
 * @property tags Provider search tags.
 * @property isAdded Whether the server added this emote individually, so it can be removed.
 * @property composeToken The token that names this emote in `/emote-compose`, if it composes.
 * @property sevenTvId The 7TV emote ID, present for 7TV emotes.
 */
@Serializable
public data class CatalogEmote(
    val name: String,
    val source: String,
    val image: String,
    val preview: String? = null,
    @SerialName("animated") val isAnimated: Boolean,
    @SerialName("overlaying") val isOverlay: Boolean = false,
    val tags: List<String> = emptyList(),
    @SerialName("added") val isAdded: Boolean = false,
    val composeToken: String? = null,
    @SerialName("sevenTVId") val sevenTvId: String? = null,
) {
    /** A stable identity within one catalog: the source and image path. */
    val id: String
        get() = "$source|$image"

    /** The labels that tag filters match: source, motion, overlay, added and provider tags. */
    val filterTags: List<String>
        get() {
            val labels =
                mutableListOf(
                    source,
                    if (isAnimated) "Animated" else "Static",
                    if (isOverlay) "Overlaying" else "Regular",
                )
            if (isAdded) {
                labels += "Added"
            }
            tags.filterNot(labels::contains).forEach(labels::add)
            return labels
        }

    /** Emote providers. */
    public companion object {
        /** The source name of 7TV emotes. */
        public const val SEVEN_TV: String = "7TV"
    }
}
