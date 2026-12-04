package io.github.mrewyorg.botge.core.api

import io.github.mrewyorg.botge.core.auth.AuthSession
import io.github.mrewyorg.botge.core.auth.DiscordOAuth
import io.github.mrewyorg.botge.core.auth.MemorySecretStore
import io.github.mrewyorg.botge.core.auth.OAuthTokens
import io.github.mrewyorg.botge.core.auth.SecretStore
import io.github.mrewyorg.botge.core.auth.SecretStoreException
import io.github.mrewyorg.botge.core.net.FakeTransport
import io.github.mrewyorg.botge.core.net.text
import kotlinx.coroutines.test.runTest
import kotlinx.serialization.json.Json
import java.time.Instant
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class BotgeApiTest {
    private val transport = FakeTransport()
    private val store = MemorySecretStore()
    private val now = Instant.ofEpochSecond(1_000)
    private val guildsBody =
        """{"guilds":[{"id":"1","name":"Alpha Beta","icon":"https://cdn/x.png",""" +
            """"administrator":true},{"id":"2","name":"Gamma","unknown":0}]}"""

    private fun api(refresh: String? = "r1"): BotgeApi {
        val tokens = OAuthTokens("a1", refresh, now.plusSeconds(3_600).toEpochMilli(), "identify")
        store.write(
            Json.encodeToString(OAuthTokens.serializer(), tokens).toByteArray(),
            AuthSession.TOKEN_KEY,
        )
        val session = AuthSession(DiscordOAuth("123456789012345678"), transport, store) { now }
        return BotgeApi("https://botge.example.com/app/v1", session, transport)
    }

    @Test
    fun listsGuilds() =
        runTest {
            transport.respond(200, guildsBody)

            val guilds = api().guilds()

            assertEquals(
                listOf(
                    SharedGuild("1", "Alpha Beta", "https://cdn/x.png", isAdministrator = true),
                    SharedGuild("2", "Gamma"),
                ),
                guilds,
            )
            val request = transport.requests.single()
            assertEquals("https://botge.example.com/app/v1/guilds", request.url)
            assertEquals("POST", request.method)
            assertEquals("Bearer a1", request.headers["Authorization"])
            assertEquals("application/json", request.contentType)
            assertEquals("{}", request.text)
        }

    @Test
    fun renewsOnceAfterExpiredToken() =
        runTest {
            transport.respond(401, """{"message":"expired","code":"oauth_expired"}""")
            transport.respond(
                200,
                RENEWED_TOKENS,
            )
            transport.respond(200, guildsBody)

            api().guilds()

            assertEquals("Bearer a2", transport.requests.last().headers["Authorization"])
        }

    @Test
    fun secondExpiryOrOtherUnauthorizedSignsOut() =
        runTest {
            transport.respond(401, """{"message":"expired","code":"oauth_expired"}""")
            transport.respond(
                200,
                RENEWED_TOKENS,
            )
            transport.respond(401, """{"message":"expired","code":"oauth_expired"}""")
            assertFailsWith<ApiError.SignedOut> { api().guilds() }

            transport.respond(401, "not json")
            assertFailsWith<ApiError.SignedOut> { api().guilds() }
        }

    @Test
    fun mapsSessionFailures() =
        runTest {
            transport.respond(401, """{"message":"expired","code":"oauth_expired"}""")
            assertFailsWith<ApiError.SignedOut> { api(refresh = null).guilds() }

            transport.respond(401, """{"message":"expired","code":"oauth_expired"}""")
            transport.fail()
            assertFailsWith<ApiError.Network> { api().guilds() }
        }

    @Test
    fun unsavedRenewalIsARetryableNetworkError() =
        runTest {
            val full =
                object : SecretStore by store {
                    override fun write(
                        value: ByteArray,
                        key: String,
                    ) = throw SecretStoreException("full")
                }
            val api = api()
            val session = AuthSession(DiscordOAuth("123456789012345678"), transport, full) { now }
            val failing = BotgeApi(api.baseUrl, session, transport)
            transport.respond(401, """{"message":"expired","code":"oauth_expired"}""")
            transport.respond(200, RENEWED_TOKENS)

            assertFailsWith<ApiError.Network> { failing.guilds() }

            transport.respond(200, guildsBody)
            failing.guilds()
            assertEquals("Bearer a2", transport.requests.last().headers["Authorization"])
            assertEquals(3, transport.requests.size, "the retry needs no second renewal")
        }

    @Test
    fun mapsTransportAndBodyFailures() =
        runTest {
            transport.fail()
            assertFailsWith<ApiError.Network> { api().guilds() }

            transport.respond(200, "[]")
            assertFailsWith<ApiError.MalformedResponse> { api().guilds() }

            transport.respond(200, """{"guilds":[{"id":1}]}""")
            assertFailsWith<ApiError.MalformedResponse> { api().guilds() }
        }

    @Test
    fun classifiesErrorStatuses() =
        runTest {
            transport.respond(403, """{"message":"Admins only"}""")
            assertEquals(
                ApiError.PermissionDenied("Admins only"),
                runCatching {
                    api().guilds()
                }.exceptionOrNull(),
            )

            transport.respond(500, "<html>")
            assertEquals(ApiError.Unavailable(""), runCatching { api().guilds() }.exceptionOrNull())
        }

    @Test
    fun errorOfMapsStatuses() {
        assertIs<ApiError.PermissionDenied>(ApiError.from(403, "m"))
        assertIs<ApiError.NotFound>(ApiError.from(404, "m"))
        assertIs<ApiError.Busy>(ApiError.from(429, "m"))
        assertIs<ApiError.Busy>(ApiError.from(503, "m"))
        assertIs<ApiError.Rejected>(ApiError.from(422, "m"))
        assertIs<ApiError.Unavailable>(ApiError.from(500, "m"))
    }

    @Test
    fun guildInitialsUseUpToThreeWords() {
        assertEquals("ABC", SharedGuild("1", "Alpha  Beta Charlie Delta").initials)
        assertEquals("😀B", SharedGuild("1", " 😀moji Beta").initials)
        assertEquals("", SharedGuild("1", " ").initials)
    }

    private companion object {
        const val RENEWED_TOKENS =
            """{"access_token":"a2","expires_in":60,"scope":"identify","token_type":"Bearer"}"""
    }
}
