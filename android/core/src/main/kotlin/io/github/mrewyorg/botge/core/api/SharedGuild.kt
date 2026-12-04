package io.github.mrewyorg.botge.core.api

import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable

/**
 * A server the signed-in user shares with Botge, from `POST /guilds`.
 *
 * @property id The Discord server ID.
 * @property name The server's display name.
 * @property icon The server icon URL on Discord's CDN, if the server has one.
 * @property isAdministrator Whether the user administers the server and may change its settings.
 */
@Serializable
public data class SharedGuild(
    val id: String,
    val name: String,
    val icon: String? = null,
    @SerialName("administrator") val isAdministrator: Boolean = false,
) {
    /** Up to three initials of the name's words, shown when the server has no icon. */
    val initials: String
        get() =
            name
                .split(Regex("\\s+"))
                .filter { it.isNotEmpty() }
                .take(MAX_INITIALS)
                .joinToString("") { it.substring(0, it.offsetByCodePoints(0, 1)) }
}

/** Most initials shown for a server without an icon. */
private const val MAX_INITIALS = 3
