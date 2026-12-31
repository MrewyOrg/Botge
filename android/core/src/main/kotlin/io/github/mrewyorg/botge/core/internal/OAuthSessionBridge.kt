package io.github.mrewyorg.botge.core.internal

import io.github.mrewyorg.botge.core.auth.OAuthTokens
import uniffi.botge_client_uniffi.AuthSessionHandle
import uniffi.botge_client_uniffi.EnsureTokenOutcome
import uniffi.botge_client_uniffi.OAuthTokens as FfiOAuthTokens

private const val MILLIS_PER_SECOND = 1_000L

internal class OAuthSessionBridge(
    marginSeconds: Int = 30,
) : AutoCloseable {
    private val handle = AuthSessionHandle(marginSeconds.coerceAtLeast(0).toUInt())

    val isSignedIn: Boolean
        get() = handle.isSignedIn()

    fun signIn(tokens: OAuthTokens) {
        handle.signIn(tokens.toFfi())
    }

    fun signOut(): String? = handle.signOut()

    fun ensureValidToken(nowSeconds: Long): EnsureTokenOutcome =
        handle.ensureValidToken(nowSeconds.coerceAtLeast(0L).toULong())

    fun forceRefresh(): EnsureTokenOutcome = handle.forceRefresh()

    fun completeRefresh(
        epoch: Long,
        tokens: OAuthTokens,
    ): Boolean = handle.completeRefresh(epoch.coerceAtLeast(0L).toULong(), tokens.toFfi()) != null

    fun shouldRetryOAuthExpired(): Boolean = handle.shouldRetryOauthExpired()

    override fun close() {
        handle.close()
    }

    private fun OAuthTokens.toFfi(): FfiOAuthTokens =
        FfiOAuthTokens(
            accessToken = accessToken,
            refreshToken = refreshToken,
            expiresAt = (expiresAtEpochMillis / MILLIS_PER_SECOND).coerceAtLeast(0L).toULong(),
            scope = scope,
        )
}
