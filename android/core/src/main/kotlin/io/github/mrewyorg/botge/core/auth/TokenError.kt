package io.github.mrewyorg.botge.core.auth

import kotlinx.serialization.Serializable

/**
 * Discord's token endpoint error body (RFC 6749, section 5.2).
 *
 * @property error The OAuth error code, such as `invalid_grant`.
 */
@Serializable
internal class TokenError(
    val error: String,
)
