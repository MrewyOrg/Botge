package io.github.mrewyorg.botge.app

import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asStateFlow

/** Hands shortcut and notification requests from the activity to the signed-in app. */
class LaunchRequests {
    private val pending = MutableStateFlow<LaunchRequest?>(null)

    /** The request waiting to be handled, or `null`. */
    val latest: StateFlow<LaunchRequest?> = pending.asStateFlow()

    /**
     * Records a request; it waits through login.
     *
     * @param request The request.
     */
    fun deliver(request: LaunchRequest) {
        pending.value = request
    }

    /** Forgets the handled request. */
    fun handled() {
        pending.value = null
    }
}
