package io.github.mrewyorg.botge.core.api

import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable

/**
 * One server's emote feeds and who may manage its individual 7TV additions.
 *
 * @property sevenTvSet The 7TV emote set whose emotes the server uses.
 * @property allowsEveryone Whether every member may add and remove emotes.
 * @property allowedRoleIds Roles whose members may add and remove emotes.
 */
@Serializable
public data class EmotePolicy(
    @SerialName("sevenTvSet") val sevenTvSet: String? = null,
    @SerialName("allowEveryone") val allowsEveryone: Boolean = false,
    @SerialName("allowedRoles") val allowedRoleIds: List<String> = emptyList(),
)
