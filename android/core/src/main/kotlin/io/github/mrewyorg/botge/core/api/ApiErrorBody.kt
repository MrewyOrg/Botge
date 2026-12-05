package io.github.mrewyorg.botge.core.api

import kotlinx.serialization.Serializable

/**
 * The JSON error body Botge sends with a non-success status.
 *
 * @property message A client-safe explanation.
 * @property code `oauth_expired` when the bearer token was rejected and renewing it may help.
 */
@Serializable
internal data class ApiErrorBody(
    val message: String = "",
    val code: String? = null,
)
