package io.github.mrewyorg.botge.core.settings

import kotlinx.serialization.Serializable

/**
 * A voice channel Botge can join.
 *
 * @property id The Discord channel ID.
 * @property name The channel name.
 */
@Serializable
public data class VoiceChannel(
    val id: String,
    val name: String,
)
