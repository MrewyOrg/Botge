package io.github.mrewyorg.botge.core.api

import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable

/**
 * The outcome of one item in a batch emote change.
 *
 * @property emoteId The 7TV emote ID the item named.
 * @property succeeded Whether the change was saved.
 * @property message What happened, suitable for showing.
 */
@Serializable
public data class EmoteChange(
    val emoteId: String,
    @SerialName("ok") val succeeded: Boolean,
    val message: String,
)
