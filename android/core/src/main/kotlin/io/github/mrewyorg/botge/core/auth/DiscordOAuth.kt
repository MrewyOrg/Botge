package io.github.mrewyorg.botge.core.auth

import io.github.mrewyorg.botge.core.net.HttpRequest
import io.github.mrewyorg.botge.core.net.HttpResponse
import io.github.mrewyorg.botge.core.net.HttpStatus
import kotlinx.serialization.SerializationException
import kotlinx.serialization.json.Json
import uniffi.botge_client_uniffi.BotgeCoreException
import uniffi.botge_client_uniffi.FormPair
import uniffi.botge_client_uniffi.OAuthCallbackErrorKind
import uniffi.botge_client_uniffi.buildRefreshForm
import uniffi.botge_client_uniffi.buildRevokeForm
import uniffi.botge_client_uniffi.buildTokenExchangeForm
import uniffi.botge_client_uniffi.constantTimeEq
import uniffi.botge_client_uniffi.parseDiscordTokenResponse
import uniffi.botge_client_uniffi.validateOauthCallback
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
        get() = "$callbackScheme:$CALLBACK_PATH"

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
                    STATE to state,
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
     *   URI or has no code.
     */
    public fun authorizationCode(
        callback: String,
        expectedState: String,
    ): String {
        val uri = redirect(callback) ?: throw LoginFailure.MalformedResponse
        val items = queryItems(uri.rawQuery)
        return try {
            validateOauthCallback(callback, expectedState)
        } catch (error: BotgeCoreException.OAuthCallback) {
            when (error.kind) {
                OAuthCallbackErrorKind.STATE_MISMATCH -> {
                    throw LoginFailure.StateMismatch
                }

                OAuthCallbackErrorKind.DENIED -> {
                    throw LoginFailure.Denied(items["error"].orEmpty())
                }

                OAuthCallbackErrorKind.MISSING_CODE,
                OAuthCallbackErrorKind.INVALID_URL,
                -> {
                    throw LoginFailure.MalformedResponse
                }
            }
        }
    }

    /**
     * Returns whether [callback] is Discord's answer to the login that sent [expectedState]: this
     * application's redirect URI carrying that `state`.
     *
     * Any app can open the redirect URI, so a callback that fails this check says nothing about the
     * login in progress and can be ignored.
     *
     * @param callback The URI that reached the app.
     * @param expectedState The state sent with the request.
     * @return Whether the callback answers that request.
     */
    public fun answers(
        callback: String,
        expectedState: String,
    ): Boolean {
        val uri = redirect(callback)
        return uri != null &&
            try {
                val state = queryItems(uri.rawQuery)[STATE]
                state != null && constantTimeEq(state, expectedState)
            } catch (_: LoginFailure.MalformedResponse) {
                false
            }
    }

    /** Parses [callback] when it is exactly [redirectUri] plus a query, or returns `null`. */
    private fun redirect(callback: String): URI? {
        val uri =
            try {
                URI(callback)
            } catch (_: URISyntaxException) {
                return null
            }
        val isRedirect =
            uri.scheme == callbackScheme &&
                uri.rawAuthority == null &&
                uri.rawPath == CALLBACK_PATH &&
                uri.rawFragment == null
        return uri.takeIf { isRedirect }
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
            buildTokenExchangeForm(applicationId, code, redirectUri, pkce.verifier).toPairs(),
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
            buildRefreshForm(applicationId, refreshToken).toPairs(),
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
            buildRevokeForm(applicationId, token).toPairs(),
        )

    private fun List<FormPair>.toPairs(): List<Pair<String, String>> = map { it.key to it.value }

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
        /** The query item that ties Discord's redirect to the request. */
        private const val STATE = "state"

        /** The form field naming the Discord application. */
        private const val CLIENT_ID = "client_id"

        /** The path of [redirectUri]. */
        private const val CALLBACK_PATH = "/authorize/callback"

        /** The OAuth error for a code or refresh token that Discord no longer accepts. */
        private const val INVALID_GRANT = "invalid_grant"

        /** Milliseconds in one second. */
        private const val MILLIS_PER_SECOND = 1_000L

        /** Statuses that carry an OAuth error body (RFC 6749, section 5.2). */
        private val GRANT_ERROR_STATUSES = setOf(HttpStatus.BAD_REQUEST, HttpStatus.UNAUTHORIZED)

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
         * @throws LoginFailure.Rejected when Discord answers `invalid_grant`: the code or refresh
         *   token is no longer valid, so only a new login helps.
         * @throws LoginFailure.Network for other non-success statuses, such as a rate limit, which
         *   may pass; the refresh token is kept.
         * @throws LoginFailure.MalformedResponse when the body is invalid.
         */
        public fun tokens(
            response: HttpResponse,
            now: Instant,
        ): OAuthTokens {
            if (response.status !in HttpStatus.SUCCESS) {
                throw if (oauthError(response) == INVALID_GRANT) {
                    LoginFailure.Rejected
                } else {
                    LoginFailure.Network
                }
            }
            val bodyText = response.body.decodeToString()
            val decoded =
                try {
                    json.decodeFromString<TokenResponse>(bodyText)
                } catch (_: SerializationException) {
                    throw LoginFailure.MalformedResponse
                } catch (_: IllegalArgumentException) {
                    throw LoginFailure.MalformedResponse
                }
            if (!decoded.tokenType.equals("Bearer", ignoreCase = true)) {
                throw LoginFailure.MalformedResponse
            }
            val parsed =
                try {
                    parseDiscordTokenResponse(
                        status = response.status.toUShort(),
                        body = bodyText,
                        nowSecs = now.epochSecond.coerceAtLeast(0L).toULong(),
                    )
                } catch (_: BotgeCoreException.Token) {
                    throw LoginFailure.MalformedResponse
                }
            return OAuthTokens(
                accessToken = parsed.accessToken,
                refreshToken = parsed.refreshToken,
                expiresAtEpochMillis = parsed.expiresAt.toLong() * MILLIS_PER_SECOND,
                scope = parsed.scope,
            )
        }

        /** The OAuth `error` code of a 400 or 401 answer, or `null` for anything else. */
        private fun oauthError(response: HttpResponse): String? {
            if (response.status !in GRANT_ERROR_STATUSES) {
                return null
            }
            return try {
                json.decodeFromString<TokenError>(response.body.decodeToString()).error
            } catch (_: SerializationException) {
                null
            } catch (_: IllegalArgumentException) {
                null
            }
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
