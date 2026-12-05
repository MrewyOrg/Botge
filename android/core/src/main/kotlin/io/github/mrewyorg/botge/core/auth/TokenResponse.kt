package io.github.mrewyorg.botge.core.auth

import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable

/** Discord's token endpoint body. */
@Serializable
internal data class TokenResponse(
    @SerialName("access_token") val accessToken: String,
    @SerialName("expires_in") val expiresIn: Long,
    @SerialName("refresh_token") val refreshToken: String? = null,
    val scope: String,
    @SerialName("token_type") val tokenType: String,
)
