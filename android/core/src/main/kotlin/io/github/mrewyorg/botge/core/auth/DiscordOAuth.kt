package io.github.mrewyorg.botge.core.auth

import io.github.mrewyorg.botge.core.net.HttpRequest
import io.github.mrewyorg.botge.core.net.HttpResponse
import io.github.mrewyorg.botge.core.net.HttpStatus
import kotlinx.serialization.SerializationException
import kotlinx.serialization.json.Json
import java.net.URI
import java.net.URISyntaxException
import java.net.URLDecoder
import java.net.URLEncoder
import java.time.Instant

/**
 * Builds and interprets Discord OAuth2 requests for a public client using PKCE.
 *
 * The app is a public client: it holds no client secret, so every code exchange carries the
 * PKCE verifier. Only the `identify` scope is requested; server membership comes from Botge.
 *
 * @property applicationId The Discord application (client) ID.
 */
public class DiscordOAuth(
    public val applicationId: String,
) {
    /** The URL scheme Discord redirects to, registered by the app's login callback activity. */
    public val callbackScheme: String
        get() = "discord-$applicationId"

    /** The redirect URI registered on the Discord application; the iPhone app uses the same one. */
    public val redirectUri: String
        get() = "$callbackScheme:/authorize/callback"

    /**
     * Returns the authorization page URL opened in a Custom Tab.
     *
     * @param pkce The pair whose challenge the URL carries.
     * @param state A random value the callback must echo.
     * @return The URL to open.
     */
    public fun authorizationUrl(
        pkce: Pkce,
        state: String,
    ): String =
        AUTHORIZE_URL + "?" +
            formBody(
                listOf(
                    "response_type" to "code",
                    CLIENT_ID to applicationId,
                    "scope" to SCOPE,
                    "redirect_uri" to redirectUri,
                    "code_challenge" to pkce.challenge,
                    "code_challenge_method" to "S256",
                    "state" to state,
                ),
            )

    /**
     * Extracts the authorization code from Discord's redirect.
     *
     * @param callback The URI Discord redirected to.
     * @param expectedState The state sent with the request.
     * @return The authorization code.
     * @throws LoginFailure.StateMismatch when `state` differs from [expectedState].
     * @throws LoginFailure.Denied for an OAuth error.
     * @throws LoginFailure.MalformedResponse when the callback is not this application's redirect
     *   or has no code.
     */
    public fun authorizationCode(
        callback: String,
        expectedState: String,
    ): String {
        val uri =
            try {
                URI(callback)
            } catch (_: URISyntaxException) {
                throw LoginFailure.MalformedResponse
            }
        if (uri.scheme != callbackScheme) {
            throw LoginFailure.MalformedResponse
        }

        val items = queryItems(uri.rawQuery)
        if (items["state"] != expectedState) {
            throw LoginFailure.StateMismatch
        }
        items["error"]?.let { throw LoginFailure.Denied(it) }
        val code = items["code"]
        if (code.isNullOrEmpty()) {
            throw LoginFailure.MalformedResponse
        }
        return code
    }

    /**
     * Returns the request that exchanges an authorization code and PKCE verifier for tokens.
     *
     * @param code The authorization code.
     * @param pkce The pair whose challenge started the login.
     * @return A form-encoded `POST` to the token endpoint.
     */
    public fun tokenRequest(
        code: String,
        pkce: Pkce,
    ): HttpRequest =
        formRequest(
            TOKEN_URL,
            listOf(
                CLIENT_ID to applicationId,
                "grant_type" to "authorization_code",
                "code" to code,
                "redirect_uri" to redirectUri,
                "code_verifier" to pkce.verifier,
            ),
        )

    /**
     * Returns the request that renews tokens with a refresh token.
     *
     * @param refreshToken The refresh token Discord issued.
     * @return A form-encoded `POST` to the token endpoint.
     */
    public fun refreshRequest(refreshToken: String): HttpRequest =
        formRequest(
            TOKEN_URL,
            listOf(
                CLIENT_ID to applicationId,
                "grant_type" to "refresh_token",
                "refresh_token" to refreshToken,
            ),
        )

    /**
     * Returns the request that revokes a token at logout.
     *
     * @param token The access token to revoke.
     * @return A form-encoded `POST` to the revoke endpoint.
     */
    public fun revokeRequest(token: String): HttpRequest =
        formRequest(
            REVOKE_URL,
            listOf(
                CLIENT_ID to applicationId,
                "token" to token,
                "token_type_hint" to "access_token",
            ),
        )

    private fun formRequest(
        url: String,
        fields: List<Pair<String, String>>,
    ): HttpRequest =
        HttpRequest(
            url = url,
            method = "POST",
            headers = mapOf("Accept" to "application/json"),
            body = formBody(fields).toByteArray(Charsets.UTF_8),
            contentType = "application/x-www-form-urlencoded",
        )

    /** Endpoints, the requested scope and response decoding. */
    public companion object {
        /** The form field naming the Discord application. */
        private const val CLIENT_ID = "client_id"

        /** The only scope Botge requests. */
        public const val SCOPE: String = "identify"

        /** The authorization page. */
        internal const val AUTHORIZE_URL: String = "https://discord.com/oauth2/authorize"

        /** The code exchange and refresh endpoint. */
        internal const val TOKEN_URL: String = "https://discord.com/api/v10/oauth2/token"

        /** The token revocation endpoint. */
        internal const val REVOKE_URL: String = "https://discord.com/api/v10/oauth2/token/revoke"

        private val json = Json { ignoreUnknownKeys = true }

        /**
         * Decodes a token endpoint response.
         *
         * @param response The HTTP response.
         * @param now The time the response arrived, for the expiry date.
         * @return The issued tokens.
         * @throws LoginFailure.Rejected for a 4xx answer.
         * @throws LoginFailure.Network for other non-success statuses.
         * @throws LoginFailure.MalformedResponse when the body is invalid.
         */
        public fun tokens(
            response: HttpResponse,
            now: Instant,
        ): OAuthTokens {
            when (response.status) {
                in HttpStatus.SUCCESS -> Unit
                in HttpStatus.CLIENT_ERROR -> throw LoginFailure.Rejected
                else -> throw LoginFailure.Network
            }
            val body =
                try {
                    json.decodeFromString<TokenResponse>(response.body.decodeToString())
                } catch (_: SerializationException) {
                    throw LoginFailure.MalformedResponse
                } catch (_: IllegalArgumentException) {
                    throw LoginFailure.MalformedResponse
                }
            if (!body.tokenType.equals("Bearer", ignoreCase = true) ||
                body.accessToken.isEmpty() ||
                body.expiresIn <= 0
            ) {
                throw LoginFailure.MalformedResponse
            }
            return OAuthTokens(
                accessToken = body.accessToken,
                refreshToken = body.refreshToken,
                expiresAtEpochMillis = now.plusSeconds(body.expiresIn).toEpochMilli(),
                scope = body.scope,
            )
        }

        /**
         * Encodes ordered fields as an `application/x-www-form-urlencoded` body.
         *
         * Spaces become `%20` rather than `+`, matching the iPhone app, so only RFC 3986
         * unreserved characters stay unescaped.
         *
         * @param fields Names and values, in order.
         * @return `name=value` pairs joined by `&`.
         */
        internal fun formBody(fields: List<Pair<String, String>>): String =
            fields.joinToString("&") { (name, value) -> "${escape(name)}=${escape(value)}" }

        /** Percent-encodes everything except RFC 3986 unreserved characters in [text]. */
        internal fun escape(text: String): String {
            val encoded = URLEncoder.encode(text, Charsets.UTF_8)
            return encoded.replace("+", "%20").replace("*", "%2A").replace("%7E", "~")
        }

        /** Splits a raw query into decoded names and values; a repeated name keeps the last. */
        internal fun queryItems(rawQuery: String?): Map<String, String> =
            rawQuery
                .orEmpty()
                .split('&')
                .filter { it.isNotEmpty() }
                .associate { item ->
                    val name = item.substringBefore('=')
                    val value = item.substringAfter('=', missingDelimiterValue = "")
                    decode(name) to decode(value)
                }

        /** Decodes one percent-encoded query component, rejecting malformed escapes. */
        internal fun decode(text: String): String =
            try {
                URLDecoder.decode(text, Charsets.UTF_8)
            } catch (_: IllegalArgumentException) {
                throw LoginFailure.MalformedResponse
            }
    }
}
