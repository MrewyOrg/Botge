package io.github.mrewyorg.botge.servers

import androidx.lifecycle.ViewModel
import androidx.lifecycle.viewModelScope
import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.BotgeApi
import io.github.mrewyorg.botge.core.auth.AuthSession
import io.github.mrewyorg.botge.core.auth.SecretStoreException
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asStateFlow
import kotlinx.coroutines.flow.update
import kotlinx.coroutines.launch

/**
 * Loads the servers the user shares with Botge and remembers the selected one.
 *
 * @param api Calls Botge.
 * @param session Signs out when Discord no longer accepts the login.
 * @param selection The remembered server.
 */
class ServersViewModel(
    private val api: BotgeApi,
    private val session: AuthSession,
    private val selection: ServerSelection,
) : ViewModel() {
    private val state = MutableStateFlow(ServersUiState(selectedId = selection.selectedId.value))

    /** What the server list shows. */
    val uiState: StateFlow<ServersUiState> = state.asStateFlow()

    init {
        refresh()
        viewModelScope.launch {
            selection.selectedId.collect { id -> state.update { it.copy(selectedId = id) } }
        }
    }

    /** Reloads the servers; the current list stays visible meanwhile. */
    fun refresh() {
        if (state.value.isRefreshing) {
            return
        }
        state.update { it.copy(isRefreshing = true) }
        viewModelScope.launch {
            try {
                val guilds = api.guilds()
                state.update {
                    it.copy(guilds = guilds, hasLoaded = true, isRefreshing = false, failure = null)
                }
            } catch (_: ApiError.SignedOut) {
                state.update { it.copy(isRefreshing = false) }
                signOut()
            } catch (failure: ApiError) {
                state.update { it.copy(isRefreshing = false, failure = failure) }
            }
        }
    }

    /**
     * Selects a server.
     *
     * @param id The Discord server ID.
     */
    fun select(id: String) {
        selection.select(id)
    }

    /**
     * Logs out: removes the saved login, revokes the token when possible and forgets the selection.
     *
     * When the saved login cannot be removed, the user stays signed in and is told, so the next
     * launch does not sign them back in unexpectedly.
     */
    fun signOut() {
        viewModelScope.launch {
            val signedOut =
                try {
                    session.signOut()
                    true
                } catch (_: SecretStoreException) {
                    !session.isSignedIn.value
                }
            if (signedOut) {
                selection.clear()
            } else {
                state.update { it.copy(signOutFailed = true) }
            }
        }
    }

    /** Closes the message that logging out failed. */
    fun dismissSignOutFailure() {
        state.update { it.copy(signOutFailed = false) }
    }
}
