package io.github.mrewyorg.botge.core.settings

import io.github.mrewyorg.botge.core.api.EmotePolicy

/**
 * A saved emote policy with the server's roles for the manager picker.
 *
 * @property policy The saved policy.
 * @property roles Roles the administrator can allow, in Discord's order.
 */
public data class EmotePolicyOptions(
    val policy: EmotePolicy,
    val roles: List<GuildRole>,
)

/**
 * The role picker entries: the server's roles, then saved roles it no longer lists, so they stay
 * visible until the user removes them.
 *
 * @param unavailableName The name shown for a saved role the server no longer lists.
 * @return The entries in order.
 */
public fun EmotePolicyOptions.choices(unavailableName: String): List<GuildRole> {
    val known = roles.map(GuildRole::id).toSet()
    return roles +
        policy.allowedRoleIds.filter { it !in known }.map { GuildRole(it, unavailableName) }
}
