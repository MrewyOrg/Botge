package io.github.mrewyorg.botge.core.settings

import io.github.mrewyorg.botge.core.api.EmotePolicy
import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable

/**
 * The policy answer: the policy fields beside `roles`.
 *
 * @property sevenTvSet The 7TV emote set.
 * @property allowsEveryone Whether every member may manage emotes.
 * @property allowedRoleIds Roles allowed to manage emotes.
 * @property roles The server's roles.
 */
@Serializable
internal data class PolicyResponse(
    @SerialName("sevenTvSet") val sevenTvSet: String? = null,
    @SerialName("allowEveryone") val allowsEveryone: Boolean = false,
    @SerialName("allowedRoles") val allowedRoleIds: List<String> = emptyList(),
    val roles: List<GuildRole>,
)

/** The policy and roles the answer describes. */
internal val PolicyResponse.options: EmotePolicyOptions
    get() = EmotePolicyOptions(EmotePolicy(sevenTvSet, allowsEveryone, allowedRoleIds), roles)
