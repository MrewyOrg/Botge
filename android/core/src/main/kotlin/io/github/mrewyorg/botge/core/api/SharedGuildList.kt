package io.github.mrewyorg.botge.core.api

import kotlinx.serialization.Serializable

/**
 * The body of `POST /guilds`.
 *
 * @property guilds The servers, sorted by name.
 */
@Serializable
internal data class SharedGuildList(
    val guilds: List<SharedGuild>,
)
