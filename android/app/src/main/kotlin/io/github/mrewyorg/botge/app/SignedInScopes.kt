package io.github.mrewyorg.botge.app

import androidx.lifecycle.ViewModel
import androidx.lifecycle.ViewModelStore
import androidx.lifecycle.ViewModelStoreOwner

/**
 * Owns the view models of the signed-in app, so they end with the login or the selected server
 * instead of living as long as the activity.
 *
 * The signed-in scope holds what belongs to the account, such as the server list. Each server scope
 * holds that server's emotes, Guess room and settings; switching servers ends the old one, which
 * leaves its match and drops its drafts. It is itself a view model, so it survives configuration
 * changes.
 */
class SignedInScopes : ViewModel() {
    private var signedIn: Scope? = null
    private val servers = mutableMapOf<String, ServerScope>()

    /** The account's scope, created on first use after a login. */
    val account: ViewModelStoreOwner
        get() = signedIn ?: Scope().also { signedIn = it }

    /**
     * The scope of [guildId], created on first use.
     *
     * @param guildId The selected server's Discord ID.
     * @return The server's scope.
     */
    fun server(guildId: String): ServerScope = servers.getOrPut(guildId) { ServerScope(guildId) }

    /**
     * Ends every server scope except the one of [guildId], once the selection changed.
     *
     * @param guildId The selected server, or `null` when none is selected.
     */
    fun keepOnly(guildId: String?) {
        val ended = servers.keys - setOfNotNull(guildId)
        ended.forEach { servers.remove(it)?.viewModelStore?.clear() }
    }

    /** Ends every scope, at logout, so nothing of the old account outlives it. */
    fun endAll() {
        keepOnly(null)
        signedIn?.viewModelStore?.clear()
        signedIn = null
    }

    override fun onCleared() {
        endAll()
    }

    /** A store of view models with the lifetime of its scope. */
    private class Scope : ViewModelStoreOwner {
        override val viewModelStore: ViewModelStore = ViewModelStore()
    }
}
