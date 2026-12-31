package io.github.mrewyorg.botge.core.auth

import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable

/** Discord's token endpoint token type check. */
@Serializable
internal data class TokenResponse(
    @SerialName("token_type") val tokenType: String,
)
