package io.github.mrewyorg.botge.core.api

import io.github.mrewyorg.botge.core.auth.AuthSession
import io.github.mrewyorg.botge.core.auth.LoginFailure
import io.github.mrewyorg.botge.core.auth.SecretStoreException
import io.github.mrewyorg.botge.core.auth.SignedOutException
import io.github.mrewyorg.botge.core.net.HttpStatus
import kotlinx.coroutines.runBlocking
import kotlinx.serialization.SerializationException
import okhttp3.Interceptor
import okhttp3.Request
import okhttp3.Response

/**
 * Sends the signed-in user's bearer token with Guess round images, which Botge serves only to
 * players seated in the room.
 *
 * Only requests below `game/image/` of the app API get the token; emote images from other hosts
 * never see it. When Botge reports an expired token (`oauth_expired`), the token is renewed once
 * and the image is requested again, like [BotgeApi] does for its calls.
 *
 * @param baseUrl The app API base URL, such as `https://botge.example.com/botge-api/app/v1`.
 * @param session Provides and renews the bearer token.
 */
internal class RoundImageAuthorization(
    baseUrl: String,
    private val session: AuthSession,
) : Interceptor {
    private val prefix = "$baseUrl/game/image/"

    override fun intercept(chain: Interceptor.Chain): Response {
        val request = chain.request()
        val token = if (request.url.toString().startsWith(prefix)) bearer(renew = false) else null
        val response = chain.proceed(token?.let { request.withBearer(it) } ?: request)
        val expired = token != null && response.hasExpiredToken()
        val renewed = if (expired) bearer(renew = true) else null
        if (renewed == null) {
            return response
        }
        response.close()
        return chain.proceed(request.withBearer(renewed))
    }

    /**
     * The access token, or `null` when there is none to send; the server then refuses the image.
     *
     * A renewal whose save failed still holds the new tokens in memory, so the token is read
     * again once instead of sending no bearer. OkHttp calls interceptors on its own threads, so
     * waiting for the session here blocks no UI.
     */
    private fun bearer(
        renew: Boolean,
        again: Boolean = true,
    ): String? =
        try {
            runBlocking { if (renew) session.renew().accessToken else session.accessToken() }
        } catch (_: SecretStoreException) {
            if (again) bearer(renew = false, again = false) else null
        } catch (_: SignedOutException) {
            null
        } catch (_: LoginFailure) {
            null
        }

    private fun Request.withBearer(token: String): Request =
        newBuilder().header("Authorization", "Bearer $token").build()

    private fun Response.hasExpiredToken(): Boolean {
        if (code != HttpStatus.UNAUTHORIZED) {
            return false
        }
        val body = peekBody(MAX_ERROR_BYTES).string()
        return try {
            apiJson.decodeFromString(ApiErrorBody.serializer(), body).code == EXPIRED_TOKEN
        } catch (_: SerializationException) {
            false
        } catch (_: IllegalArgumentException) {
            false
        }
    }

    private companion object {
        /** The code Botge sends when it rejected the bearer token. */
        const val EXPIRED_TOKEN = "oauth_expired"

        /** Error bodies are short JSON objects; this bounds how much of one is read. */
        const val MAX_ERROR_BYTES = 4_096L
    }
}
