package io.github.mrewyorg.botge.core.api

import io.github.mrewyorg.botge.core.auth.AuthSession
import io.github.mrewyorg.botge.core.auth.LoginFailure
import io.github.mrewyorg.botge.core.auth.SecretStoreException
import io.github.mrewyorg.botge.core.auth.SignedOutException
import io.github.mrewyorg.botge.core.internal.decodeGuildsWithDefaults
import io.github.mrewyorg.botge.core.internal.mapApiErrorInfo
import io.github.mrewyorg.botge.core.internal.toCoreApiError
import io.github.mrewyorg.botge.core.net.HttpRequest
import io.github.mrewyorg.botge.core.net.HttpStatus
import io.github.mrewyorg.botge.core.net.HttpTransport
import kotlinx.serialization.SerializationException
import kotlinx.serialization.json.Json
import okhttp3.Interceptor
import uniffi.botge_client_uniffi.ApiErrorInfo
import uniffi.botge_client_uniffi.ApiErrorKind
import uniffi.botge_client_uniffi.BotgeCoreException
import uniffi.botge_client_uniffi.mapHttpError
import java.io.IOException

/**
 * Calls the Botge app API (`/app/v1`) with the signed-in user's Discord token.
 *
 * Every request is a JSON `POST`, like the Activity's. When Botge reports an expired token
 * (`oauth_expired`), the client renews it once and retries, mirroring the Activity.
 *
 * @property baseUrl The app API base URL, such as `https://botge.example.com/botge-api/app/v1`.
 * @param session Provides and renews the bearer token.
 * @param transport Sends requests.
 */
public class BotgeApi(
    internal val baseUrl: String,
    private val session: AuthSession,
    private val transport: HttpTransport,
) {
    /**
     * Lists the servers the user shares with Botge, sorted by name.
     *
     * @return The shared servers.
     * @throws ApiError for rejected, failed or malformed requests.
     */
    public suspend fun guilds(): List<SharedGuild> =
        decodeCore { decodeGuildsWithDefaults(postJson("guilds", "{}")) }

    /**
     * An OkHttp interceptor that sends this API's bearer token with Guess round images, renewing it
     * once when Botge reports it expired. Requests to other URLs pass through unchanged.
     *
     * @return The interceptor, for the client that loads images.
     */
    public fun roundImageAuthorization(): Interceptor = RoundImageAuthorization(baseUrl, session)

    /**
     * Posts a JSON string [bodyJson] to [path] and returns the raw UTF-8 response string.
     *
     * @param path The route below the API base URL.
     * @param bodyJson The serialized JSON request body.
     * @return The raw response text.
     * @throws ApiError.SignedOut when the token cannot be renewed, and other [ApiError] cases for
     *   failed or rejected requests.
     */
    internal suspend fun postJson(
        path: String,
        bodyJson: String,
    ): String = send(path, bodyJson, renewed = false).decodeToString()

    internal inline fun <T> decodeCore(block: () -> T): T =
        try {
            block()
        } catch (error: BotgeCoreException) {
            throw error.toCoreApiError()
        }

    private suspend fun send(
        path: String,
        bodyJson: String,
        renewed: Boolean,
    ): ByteArray {
        val token = bearer(renew = renewed)
        val request =
            HttpRequest(
                url = "$baseUrl/$path",
                method = "POST",
                headers = mapOf("Authorization" to "Bearer $token", "Accept" to "application/json"),
                body = bodyJson.toByteArray(),
                contentType = "application/json",
            )
        val response =
            try {
                transport.send(request)
            } catch (_: IOException) {
                throw ApiError.Network
            }
        if (response.isSuccess) {
            return response.body
        }

        val failure = decodeFailure(response.body)
        if (response.status == HttpStatus.UNAUTHORIZED) {
            if (failure?.code != EXPIRED_CODE || renewed) {
                throw ApiError.SignedOut
            }
            return send(path, bodyJson, renewed = true)
        }
        val mapped = mapHttpError(response.status.toUShort(), response.body)
        val explanation = failure?.message.orEmpty()
        val effectiveKind =
            if (mapped.kind == ApiErrorKind.MALFORMED &&
                response.status in HttpStatus.CLIENT_ERROR
            ) {
                ApiErrorKind.INVALID_INPUT
            } else {
                mapped.kind
            }
        throw mapApiErrorInfo(response.status, ApiErrorInfo(effectiveKind, explanation))
    }

    private suspend fun bearer(renew: Boolean): String =
        try {
            if (renew) session.renew().accessToken else session.accessToken()
        } catch (_: SignedOutException) {
            throw ApiError.SignedOut
        } catch (_: LoginFailure) {
            throw ApiError.Network
        } catch (_: SecretStoreException) {
            // The renewed token is kept in memory, so retrying the request can succeed.
            throw ApiError.Network
        }

    private fun decodeFailure(body: ByteArray): ApiErrorBody? =
        try {
            apiJson.decodeFromString(ApiErrorBody.serializer(), body.decodeToString())
        } catch (_: SerializationException) {
            null
        } catch (_: IllegalArgumentException) {
            null
        }
}

/** The code Botge sends when it rejected the bearer token. */
private const val EXPIRED_CODE = "oauth_expired"

/** Decodes API error bodies, ignoring fields newer servers add. */
internal val apiJson = Json { ignoreUnknownKeys = true }
