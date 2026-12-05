package io.github.mrewyorg.botge.core.api

import kotlinx.serialization.Serializable

/**
 * An answer that only confirms what happened.
 *
 * @property message The confirmation, suitable for showing.
 */
@Serializable
internal data class MessageResponse(
    val message: String,
)
