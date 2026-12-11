package io.github.mrewyorg.botge.servers

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.SharedGuild

/**
 * What the server list shows.
 *
 * @property guilds The servers, once loaded.
 * @property hasLoaded Whether a load succeeded, so an empty list means no shared servers.
 * @property isRefreshing Whether a load is running.
 * @property failure Why the last load failed, if it did.
 * @property selectedId The selected server's ID.
 * @property signOutFailed Whether the saved login could not be removed, so the user is still in.
 */
data class ServersUiState(
    val guilds: List<SharedGuild> = emptyList(),
    val hasLoaded: Boolean = false,
    val isRefreshing: Boolean = false,
    val failure: ApiError? = null,
    val selectedId: String? = null,
    val signOutFailed: Boolean = false,
)
