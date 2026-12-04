package io.github.mrewyorg.botge.core.auth

import io.github.mrewyorg.botge.core.net.HttpResponse
import java.time.Instant
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class DiscordOAuthTest {
    private val oauth = DiscordOAuth("123456789012345678")
    private val pkce = Pkce("dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk")
    private val now = Instant.ofEpochSecond(1_000)

    private fun callback(query: String) = "discord-123456789012345678:/authorize/callback?$query"

    @Test
    fun matchesTheIPhoneRedirect() {
        assertEquals("discord-123456789012345678", oauth.callbackScheme)
        assertEquals("discord-123456789012345678:/authorize/callback", oauth.redirectUri)
    }

    @Test
    fun buildsTheAuthorizationUrl() {
        val url = oauth.authorizationUrl(pkce, "st ate")

        assertEquals(
            "https://discord.com/oauth2/authorize?response_type=code&client_id=123456789012345678" +
                "&scope=identify" +
                "&redirect_uri=discord-123456789012345678%3A%2Fauthorize%2Fcallback" +
                "&code_challenge=E9Melhoa2OwvFrEMTJguCHaoeK1t8URWbuGJSstw-cM" +
                "&code_challenge_method=S256&state=st%20ate",
            url,
        )
    }

    @Test
    fun extractsTheCode() {
        assertEquals("abc", oauth.authorizationCode(callback("code=abc&state=s%3D1&x"), "s=1"))
    }

    @Test
    fun rejectsForeignOrBrokenCallbacks() {
        assertFailsWith<LoginFailure.MalformedResponse> {
            oauth.authorizationCode("https://evil.example/?code=a&state=s", "s")
        }
        assertFailsWith<LoginFailure.MalformedResponse> {
            oauth.authorizationCode("::not a uri", "s")
        }
        listOf(
            "discord-123456789012345678://evil/authorize/callback?code=a&state=s",
            "discord-123456789012345678:/other?code=a&state=s",
            "discord-123456789012345678:/authorize/callback/x?code=a&state=s",
            "discord-123456789012345678:/authorize/callback?code=a&state=s#f",
            "discord-123456789012345678:authorize/callback?code=a&state=s",
        ).forEach { uri ->
            assertFailsWith<LoginFailure.MalformedResponse>(uri) {
                oauth.authorizationCode(uri, "s")
            }
        }
        assertFailsWith<LoginFailure.MalformedResponse> {
            oauth.authorizationCode(callback("state=s"), "s")
        }
        assertFailsWith<LoginFailure.MalformedResponse> {
            oauth.authorizationCode(callback("state=s&code="), "s")
        }
        assertFailsWith<LoginFailure.MalformedResponse> {
            oauth.authorizationCode(callback("state=s&code=%zz"), "s")
        }
        assertFailsWith<LoginFailure.StateMismatch> {
            oauth.authorizationCode(callback("code=a&state=other"), "s")
        }
        assertFailsWith<LoginFailure.StateMismatch> {
            oauth.authorizationCode("discord-123456789012345678:/authorize/callback", "s")
        }
        val denied =
            assertFailsWith<LoginFailure.Denied> {
                oauth.authorizationCode(callback("error=access_denied&state=s"), "s")
            }
        assertEquals("access_denied", denied.reason)
    }

    @Test
    fun recognizesTheAnswerToThisLogin() {
        assertTrue(oauth.answers(callback("code=a&state=s"), "s"))
        assertTrue(oauth.answers(callback("error=access_denied&state=s"), "s"))
        assertFalse(oauth.answers(callback("code=a&state=other"), "s"))
        assertFalse(oauth.answers(callback("code=a"), "s"))
        assertFalse(oauth.answers(callback("code=%zz&state=s"), "s"))
        assertFalse(oauth.answers("discord-123456789012345678:/other?state=s", "s"))
        assertFalse(oauth.answers("discord-1:/authorize/callback?state=s", "s"))
        assertFalse(oauth.answers("::not a uri", "s"))
    }

    @Test
    fun buildsFormRequests() {
        val token = oauth.tokenRequest("c*de", pkce)
        assertEquals("https://discord.com/api/v10/oauth2/token", token.url)
        assertEquals("POST", token.method)
        assertEquals("application/x-www-form-urlencoded", token.contentType)
        assertEquals("application/json", token.headers["Accept"])
        assertEquals(
            "client_id=123456789012345678&grant_type=authorization_code&code=c%2Ade" +
                "&redirect_uri=discord-123456789012345678%3A%2Fauthorize%2Fcallback" +
                "&code_verifier=dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk",
            token.body?.decodeToString(),
        )

        val refresh = oauth.refreshRequest("r~1")
        assertEquals(
            "client_id=123456789012345678&grant_type=refresh_token&refresh_token=r~1",
            refresh.body?.decodeToString(),
        )

        val revoke = oauth.revokeRequest("t")
        assertEquals("https://discord.com/api/v10/oauth2/token/revoke", revoke.url)
        assertEquals(
            "client_id=123456789012345678&token=t&token_type_hint=access_token",
            revoke.body?.decodeToString(),
        )
    }

    @Test
    fun decodesTokens() {
        val body =
            """{"access_token":"a","expires_in":60,"refresh_token":"r",""" +
                """"scope":"identify","token_type":"bearer","extra":1}"""

        val tokens = DiscordOAuth.tokens(HttpResponse(200, body.toByteArray()), now)

        assertEquals(OAuthTokens("a", "r", 1_060_000, "identify"), tokens)
        assertEquals(Instant.ofEpochSecond(1_060), tokens.expiresAt)
    }

    @Test
    fun decodesTokensWithoutRefreshToken() {
        val body =
            """{"access_token":"a","expires_in":60,"scope":"identify",""" +
                """"token_type":"Bearer"}"""

        assertNull(DiscordOAuth.tokens(HttpResponse(200, body.toByteArray()), now).refreshToken)
    }

    @Test
    fun classifiesTokenFailures() {
        fun decode(
            status: Int,
            body: String,
        ) = DiscordOAuth.tokens(HttpResponse(status, body.toByteArray()), now)

        val invalidGrant = """{"error":"invalid_grant","error_description":"Invalid token"}"""
        assertFailsWith<LoginFailure.Rejected> { decode(400, invalidGrant) }
        assertFailsWith<LoginFailure.Rejected> { decode(401, invalidGrant) }
        // Only invalid_grant means the grant is gone; everything else may pass.
        assertFailsWith<LoginFailure.Network> { decode(429, """{"message":"rate limited"}""") }
        assertFailsWith<LoginFailure.Network> { decode(403, invalidGrant) }
        assertFailsWith<LoginFailure.Network> { decode(400, """{"error":"invalid_request"}""") }
        assertFailsWith<LoginFailure.Network> { decode(400, "") }
        assertFailsWith<LoginFailure.Network> { decode(400, """{"error":1}""") }
        assertFailsWith<LoginFailure.Network> { decode(502, "") }
        assertFailsWith<LoginFailure.MalformedResponse> { decode(200, "nope") }
        assertFailsWith<LoginFailure.MalformedResponse> { decode(200, """{"access_token":1}""") }
        assertFailsWith<LoginFailure.MalformedResponse> {
            decode(200, """{"access_token":"a","expires_in":60,"scope":"","token_type":"mac"}""")
        }
        assertFailsWith<LoginFailure.MalformedResponse> {
            decode(200, """{"access_token":"","expires_in":60,"scope":"","token_type":"Bearer"}""")
        }
        assertFailsWith<LoginFailure.MalformedResponse> {
            decode(200, """{"access_token":"a","expires_in":0,"scope":"","token_type":"Bearer"}""")
        }
    }

    @Test
    fun reportsRetryableFailures() {
        assertTrue(LoginFailure.Network.isRetryable)
        assertTrue(LoginFailure.BrowserUnavailable.isRetryable)
        assertFalse(LoginFailure.Cancelled.isRetryable)
        assertFalse(LoginFailure.Denied("x").isRetryable)
        assertFalse(LoginFailure.Rejected.isRetryable)
        assertFalse(LoginFailure.StateMismatch.isRetryable)
        assertFalse(LoginFailure.MalformedResponse.isRetryable)
    }
}
