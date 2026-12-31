package io.github.mrewyorg.botge.core.auth

import io.github.mrewyorg.botge.core.net.HttpRequest
import io.github.mrewyorg.botge.core.net.HttpTransport
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asStateFlow
import kotlinx.coroutines.sync.Mutex
import kotlinx.coroutines.sync.withLock
import kotlinx.serialization.SerializationException
import kotlinx.serialization.json.Json
import uniffi.botge_client_uniffi.AuthSessionHandle
import uniffi.botge_client_uniffi.EnsureTokenOutcome
import java.io.IOException
import java.time.Instant
import uniffi.botge_client_uniffi.OAuthTokens as FfiOAuthTokens

/**
 * Owns the signed-in user's Discord tokens: login exchange, renewal, persistence and logout.
 *
 * Concurrent callers that need a fresh token share one renewal request. Tokens live only in the
 * [SecretStore]; nothing is written to preferences or logs.
 *
 * Saved tokens from an earlier run are restored on creation; unreadable ones are discarded, which
 * signs the user out.
 *
 * @param oauth Builds Discord token requests.
 * @param transport Sends requests to Discord.
 * @param store Persists tokens between runs.
 * @param clock Returns the current time; tests fix it.
 */
public class AuthSession(
    private val oauth: DiscordOAuth,
    private val transport: HttpTransport,
    private val store: SecretStore,
    private val clock: () -> Instant = Instant::now,
) {
    private val mutex = Mutex()
    private val handle = AuthSessionHandle(RENEWAL_MARGIN_SECS)

    @Volatile
    private var tokens: OAuthTokens? =
        restore()?.also { restored -> handle.signIn(restored.toFfi()) }

    private val signedIn = MutableStateFlow(tokens != null)

    /** Whether tokens are available, from this run or an earlier one. */
    public val isSignedIn: StateFlow<Boolean> = signedIn.asStateFlow()

    /**
     * Exchanges an authorization code from the login page and saves the tokens.
     *
     * @param code The authorization code from Discord's redirect.
     * @param pkce The pair whose challenge started the login.
     * @throws LoginFailure when Discord rejects the code or cannot be reached.
     * @throws SecretStoreException when the store refuses the tokens.
     */
    public suspend fun signIn(
        code: String,
        pkce: Pkce,
    ) {
        val issued = exchange(oauth.tokenRequest(code, pkce))
        mutex.withLock { save(issued) }
    }

    /**
     * Returns an access token that is valid for at least 30 more seconds, renewing it if needed.
     *
     * @return The access token.
     * @throws SignedOutException without tokens or when the refresh token is rejected, which signs
     *   the user out.
     * @throws LoginFailure when renewal fails for another reason.
     * @throws SecretStoreException when the renewed tokens cannot be saved; they are still used
     *   until the app ends.
     */
    public suspend fun accessToken(): String {
        val current = tokens ?: throw SignedOutException()
        if (!current.isExpiring(clock())) {
            return current.accessToken
        }
        return renew(current).accessToken
    }

    /**
     * Renews the tokens even if they look valid, after the API reported an expired token.
     *
     * When another caller renewed the tokens while this one waited, their result is returned
     * instead of sending a second request.
     *
     * @return The renewed tokens.
     * @throws SignedOutException without tokens or when the refresh token is rejected, which signs
     *   the user out.
     * @throws LoginFailure when renewal fails for another reason.
     * @throws SecretStoreException when the renewed tokens cannot be saved; they are still used
     *   until the app ends.
     */
    public suspend fun renew(): OAuthTokens = renew(tokens)

    /**
     * Revokes the access token at Discord when possible and deletes the saved tokens.
     *
     * Revocation is best effort: logout completes offline, and the token then expires on its own.
     * The saved tokens are deleted before the session forgets them, so a failed delete leaves the
     * user signed in, now and on the next launch, instead of signing them back in later.
     *
     * @throws SecretStoreException when the saved tokens cannot be deleted; nothing is revoked.
     */
    public suspend fun signOut() {
        val accessToken =
            mutex.withLock {
                val current = tokens?.accessToken
                signOutLocally()
                current
            }
        if (accessToken != null) {
            try {
                transport.send(oauth.revokeRequest(accessToken))
            } catch (_: IOException) {
                // Offline logout still succeeds; the token expires on its own.
            }
        }
    }

    private suspend fun renew(seen: OAuthTokens?): OAuthTokens =
        mutex.withLock {
            val current = tokens ?: throw SignedOutException()
            if (current == seen) refresh(current) else current
        }

    /**
     * Sends the refresh request; the caller holds [mutex].
     *
     * Discord may rotate the refresh token, so the renewed pair replaces the old one in memory even
     * when saving it fails: the next call then uses it instead of the spent refresh token.
     */
    private suspend fun refresh(current: OAuthTokens): OAuthTokens {
        val outcome = handle.forceRefresh()
        if (outcome !is EnsureTokenOutcome.StartRefresh) {
            signOutLocally(strict = false)
            throw SignedOutException()
        }
        val refreshToken = current.refreshToken ?: outcome.refreshToken
        val renewed =
            try {
                exchange(oauth.refreshRequest(refreshToken))
            } catch (_: LoginFailure.Rejected) {
                handle.failRefresh(outcome.epoch, rejected = true)
                signOutLocally(strict = false)
                throw SignedOutException()
            } catch (failure: LoginFailure) {
                handle.failRefresh(outcome.epoch, rejected = false)
                throw failure
            }
        handle.completeRefresh(outcome.epoch, renewed.toFfi())
        tokens = renewed
        save(renewed)
        return renewed
    }

    private suspend fun exchange(request: HttpRequest): OAuthTokens {
        val response =
            try {
                transport.send(request)
            } catch (_: IOException) {
                throw LoginFailure.Network
            }
        return DiscordOAuth.tokens(response, clock())
    }

    private fun save(new: OAuthTokens) {
        store.write(json.encodeToString(OAuthTokens.serializer(), new).toByteArray(), TOKEN_KEY)
        handle.signIn(new.toFfi())
        tokens = new
        signedIn.value = true
    }

    /**
     * Deletes the saved tokens, then forgets them.
     *
     * By default a failed delete keeps the user signed in. After Discord refused the tokens the
     * delete is best effort ([strict] is false), because tokens left in the store are refused again
     * on the next launch.
     */
    private fun signOutLocally(strict: Boolean = true) {
        try {
            store.delete(TOKEN_KEY)
        } catch (failure: SecretStoreException) {
            if (strict) {
                throw failure
            }
        }
        handle.signOut()
        tokens = null
        signedIn.value = false
    }

    private fun restore(): OAuthTokens? =
        try {
            val saved = store.read(TOKEN_KEY)
            saved?.let { json.decodeFromString(OAuthTokens.serializer(), it.decodeToString()) }
        } catch (_: SecretStoreException) {
            null
        } catch (_: SerializationException) {
            null
        } catch (_: IllegalArgumentException) {
            null
        }

    private fun OAuthTokens.toFfi(): FfiOAuthTokens =
        FfiOAuthTokens(
            accessToken = accessToken,
            refreshToken = refreshToken,
            expiresAt = (expiresAtEpochMillis / MILLIS_PER_SECOND).coerceAtLeast(0L).toULong(),
            scope = scope,
        )

    /** The secret store key. */
    public companion object {
        /** The secret store key holding the encoded [OAuthTokens]. */
        public const val TOKEN_KEY: String = "discord.tokens"

        /** Renewal margin in seconds. */
        private const val RENEWAL_MARGIN_SECS: UInt = 30u

        /** Milliseconds in one second. */
        private const val MILLIS_PER_SECOND = 1_000L

        private val json = Json { ignoreUnknownKeys = true }
    }
}
