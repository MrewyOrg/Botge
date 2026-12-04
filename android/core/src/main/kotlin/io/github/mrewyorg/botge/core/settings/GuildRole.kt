package io.github.mrewyorg.botge.core.settings

import kotlinx.serialization.Serializable

/**
 * A server role that can be allowed to manage emotes.
 *
 * @property id The Discord role ID.
 * @property name The role name.
 */
@Serializable
public data class GuildRole(
    val id: String,
    val name: String,
)
