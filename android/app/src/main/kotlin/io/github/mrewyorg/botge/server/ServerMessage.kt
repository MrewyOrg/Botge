package io.github.mrewyorg.botge.server

import io.github.mrewyorg.botge.core.api.ApiError

/** A one-time note the settings show in a snackbar. */
sealed interface ServerMessage {
    /** Every change was saved. */
    data object Saved : ServerMessage

    /**
     * A save failed.
     *
     * @property error Why.
     */
    data class Failed(
        val error: ApiError,
    ) : ServerMessage
}
