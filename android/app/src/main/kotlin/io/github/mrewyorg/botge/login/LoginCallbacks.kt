package io.github.mrewyorg.botge.login

import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asStateFlow
import kotlinx.coroutines.flow.getAndUpdate

/** Hands Discord's login redirect from the activity to the login screen. */
class LoginCallbacks {
    private val pending = MutableStateFlow<String?>(null)

    /** The redirect waiting to be handled, or `null`. */
    val latest: StateFlow<String?> = pending.asStateFlow()

    /**
     * Records a redirect the activity received.
     *
     * @param uri The redirect URI.
     */
    fun deliver(uri: String) {
        pending.value = uri
    }

    /**
     * Returns the waiting redirect and forgets it, so each one is handled once.
     *
     * @return The redirect, or `null` when none is waiting.
     */
    fun take(): String? = pending.getAndUpdate { null }
}
