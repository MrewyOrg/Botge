package io.github.mrewyorg.botge.servers

import kotlinx.coroutines.flow.StateFlow

/** The server the user picked, remembered between runs. */
interface ServerSelection {
    /** The selected server's ID, or `null` before the user picks one. */
    val selectedId: StateFlow<String?>

    /**
     * Remembers [id] as the selected server.
     *
     * @param id The Discord server ID.
     */
    fun select(id: String)

    /** Forgets the selection, at logout. */
    fun clear()
}
