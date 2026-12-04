package io.github.mrewyorg.botge.core.settings

import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable

/**
 * Saved voice settings with the channels Botge can join right now.
 *
 * @property settings The saved preference.
 * @property channels Channels Botge can join, in Discord's order.
 */
@Serializable
public data class VoiceOptions(
    @SerialName("voice") val settings: VoiceSettings,
    val channels: List<VoiceChannel>,
)

/**
 * The channel picker entries: the joinable channels, then a saved channel Botge can no longer
 * join, so it stays visible until the user clears it.
 *
 * @param unavailableName The name shown for the saved channel Botge cannot join.
 * @return The entries in order.
 */
public fun VoiceOptions.choices(unavailableName: String): List<VoiceChannel> {
    val saved = settings.channelId
    return if (saved == null || channels.any { it.id == saved }) {
        channels
    } else {
        channels + VoiceChannel(saved, unavailableName)
    }
}
