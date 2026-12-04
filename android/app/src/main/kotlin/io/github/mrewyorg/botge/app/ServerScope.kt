package io.github.mrewyorg.botge.app

import androidx.lifecycle.ViewModelStore
import androidx.lifecycle.ViewModelStoreOwner

/**
 * One server's view models and the state they share.
 *
 * @property guildId The server's Discord ID.
 */
class ServerScope(
    val guildId: String,
) : ViewModelStoreOwner {
    override val viewModelStore: ViewModelStore = ViewModelStore()

    /** What the server's destinations tell each other. */
    val status: ServerStatus = ServerStatus()
}
