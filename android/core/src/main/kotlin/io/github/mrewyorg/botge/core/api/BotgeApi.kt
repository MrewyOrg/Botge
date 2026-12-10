package io.github.mrewyorg.botge.core.api

import io.github.mrewyorg.botge.core.auth.AuthSession
import io.github.mrewyorg.botge.core.auth.LoginFailure
import io.github.mrewyorg.botge.core.auth.SecretStoreException
import io.github.mrewyorg.botge.core.auth.SignedOutException
import io.github.mrewyorg.botge.core.net.HttpRequest
import io.github.mrewyorg.botge.core.net.HttpStatus
import io.github.mrewyorg.botge.core.net.HttpTransport
import kotlinx.serialization.DeserializationStrategy
import kotlinx.serialization.SerializationException
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.JsonObject
import okhttp3.Interceptor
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
        post("guilds", JsonObject(emptyMap()), SharedGuildList.serializer()).guilds

    /**
     * An OkHttp interceptor that sends this API's bearer token with Guess round images, renewing it
     * once when Botge reports it expired. Requests to other URLs pass through unchanged.
     *
     * @return The interceptor, for the client that loads images.
     */
    public fun roundImageAuthorization(): Interceptor = RoundImageAuthorization(baseUrl, session)

    /**
     * Posts [body] as JSON to [path] and decodes the answer.
     *
     * @param T The response type.
     * @param path The route below the API base URL.
     * @param body The JSON request body.
     * @param deserializer Decodes the response.
     * @return The decoded response.
     * @throws ApiError.SignedOut when the token cannot be renewed, and other [ApiError] cases for
     *   failed, rejected or malformed requests.
     */
    internal suspend fun <T> post(
        path: String,
        body: JsonObject,
        deserializer: DeserializationStrategy<T>,
    ): T {
        val data = send(path, body, renewed = false)
        return try {
            apiJson.decodeFromString(deserializer, data.decodeToString())
        } catch (_: SerializationException) {
            throw ApiError.MalformedResponse
        } catch (_: IllegalArgumentException) {
            throw ApiError.MalformedResponse
        }
    }

    private suspend fun send(
        path: String,
        body: JsonObject,
        renewed: Boolean,
    ): ByteArray {
        val token = bearer(renew = renewed)
        val request =
            HttpRequest(
                url = "$baseUrl/$path",
                method = "POST",
                headers = mapOf("Authorization" to "Bearer $token", "Accept" to "application/json"),
                body = body.toString().toByteArray(),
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
            return send(path, body, renewed = true)
        }
        throw ApiError.from(response.status, failure?.message.orEmpty())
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

/** Decodes API answers, ignoring fields newer servers add. Tests use this same instance. */
internal val apiJson = Json { ignoreUnknownKeys = true }
