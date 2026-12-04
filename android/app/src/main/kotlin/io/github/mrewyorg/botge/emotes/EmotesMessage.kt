package io.github.mrewyorg.botge.emotes

import io.github.mrewyorg.botge.core.api.ApiError

/** A one-time note the emotes screen shows in a snackbar. */
sealed interface EmotesMessage {
    /**
     * Botge saved a change and explained it.
     *
     * @property text Botge's confirmation.
     */
    data class Saved(
        val text: String,
    ) : EmotesMessage

    /**
     * Every emote in a batch was saved.
     *
     * @property count How many emotes changed.
     * @property isRemoval Whether they were removed rather than added.
     */
    data class BatchSaved(
        val count: Int,
        val isRemoval: Boolean,
    ) : EmotesMessage

    /**
     * Some emotes in a batch failed; they stay selected so they can be retried.
     *
     * @property failed How many failed.
     * @property total How many were sent.
     * @property reason Botge's explanation of the first failure.
     */
    data class BatchFailed(
        val failed: Int,
        val total: Int,
        val reason: String,
    ) : EmotesMessage

    /**
     * A request failed.
     *
     * @property error Why.
     */
    data class Failed(
        val error: ApiError,
    ) : EmotesMessage

    /** The selection is full. */
    data object SelectionFull : EmotesMessage
}
