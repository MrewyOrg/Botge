package io.github.mrewyorg.botge.core.api

import io.github.mrewyorg.botge.core.auth.AuthSession
import io.github.mrewyorg.botge.core.auth.DiscordOAuth
import io.github.mrewyorg.botge.core.auth.FlakyStore
import io.github.mrewyorg.botge.core.auth.MemorySecretStore
import io.github.mrewyorg.botge.core.auth.OAuthTokens
import io.github.mrewyorg.botge.core.auth.SecretStore
import io.github.mrewyorg.botge.core.net.FakeTransport
import kotlinx.serialization.json.Json
import mockwebserver3.MockResponse
import mockwebserver3.MockWebServer
import okhttp3.OkHttpClient
import okhttp3.Request
import java.time.Instant
import kotlin.test.AfterTest
import kotlin.test.BeforeTest
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class RoundImageAuthorizationTest {
    private val server = MockWebServer()
    private val oauthTransport = FakeTransport()
    private val now = Instant.ofEpochSecond(1_000)

    @BeforeTest
    fun start() {
        server.start()
    }

    @AfterTest
    fun stop() {
        server.close()
    }

    private fun client(store: SecretStore = MemorySecretStore()): OkHttpClient {
        val tokens = OAuthTokens("a1", "r1", now.plusSeconds(3_600).toEpochMilli(), "identify")
        store.write(
            Json.encodeToString(OAuthTokens.serializer(), tokens).toByteArray(),
            AuthSession.TOKEN_KEY,
        )
        val session = AuthSession(DiscordOAuth("123456789012345678"), oauthTransport, store) { now }
        val baseUrl = server.url("/app/v1").toString()
        return OkHttpClient
            .Builder()
            .addInterceptor(RoundImageAuthorization(baseUrl, session))
            .build()
    }

    private fun get(
        client: OkHttpClient,
        path: String,
    ): Int =
        client
            .newCall(Request.Builder().url(server.url(path)).build())
            .execute()
            .use { it.code }

    @Test
    fun roundImagesCarryTheBearer() {
        server.enqueue(MockResponse.Builder().body("gif").build())

        assertEquals(200, get(client(), "/app/v1/game/image/tok-1"))

        assertEquals("Bearer a1", server.takeRequest().headers["Authorization"])
    }

    @Test
    fun otherImagesDoNotSeeTheBearer() {
        server.enqueue(MockResponse.Builder().body("png").build())

        get(client(), "/emotes/1.webp")

        assertNull(server.takeRequest().headers["Authorization"])
    }

    @Test
    fun expiredTokenIsRenewedOnce() {
        server.enqueue(
            MockResponse
                .Builder()
                .code(401)
                .body("""{"message":"expired","code":"oauth_expired"}""")
                .build(),
        )
        server.enqueue(MockResponse.Builder().body("gif").build())
        oauthTransport.respond(200, RENEWED_TOKENS)

        assertEquals(200, get(client(), "/app/v1/game/image/tok-1"))

        assertEquals("Bearer a1", server.takeRequest().headers["Authorization"])
        assertEquals("Bearer a2", server.takeRequest().headers["Authorization"])
    }

    @Test
    fun otherRefusalsAreNotRetried() {
        server.enqueue(
            MockResponse
                .Builder()
                .code(404)
                .body("""{"message":"gone"}""")
                .build(),
        )
        server.enqueue(
            MockResponse
                .Builder()
                .code(401)
                .body("""{"message":"no"}""")
                .build(),
        )
        val client = client()

        assertEquals(404, get(client, "/app/v1/game/image/tok-1"))
        assertEquals(401, get(client, "/app/v1/game/image/tok-1"))

        assertEquals(2, server.requestCount)
        assertEquals(0, oauthTransport.requests.size)
    }

    @Test
    fun aSignedOutSessionSendsNoBearer() {
        server.enqueue(MockResponse.Builder().code(400).build())
        val session =
            AuthSession(DiscordOAuth("123456789012345678"), oauthTransport, MemorySecretStore()) {
                now
            }
        val client =
            OkHttpClient
                .Builder()
                .addInterceptor(RoundImageAuthorization(server.url("/app/v1").toString(), session))
                .build()

        assertEquals(400, get(client, "/app/v1/game/image/tok-1"))

        assertNull(server.takeRequest().headers["Authorization"])
    }

    @Test
    fun aFailedRenewalKeepsTheRefusalButAnUnsavedOneIsUsed() {
        val expired = """{"message":"expired","code":"oauth_expired"}"""
        server.enqueue(
            MockResponse
                .Builder()
                .code(401)
                .body(expired)
                .build(),
        )
        server.enqueue(
            MockResponse
                .Builder()
                .code(401)
                .body(expired)
                .build(),
        )
        server.enqueue(MockResponse.Builder().body("gif").build())
        oauthTransport.fail()
        val flaky = FlakyStore()

        assertEquals(401, get(client(), "/app/v1/game/image/tok-1"))
        assertEquals(1, server.requestCount)

        // A renewal whose save fails still sends the renewed token from memory.
        oauthTransport.respond(200, RENEWED_TOKENS)
        val unsaved = client(flaky)
        flaky.failsWrites = true
        assertEquals(200, get(unsaved, "/app/v1/game/image/tok-1"))
        server.takeRequest()
        assertEquals("Bearer a1", server.takeRequest().headers["Authorization"])
        assertEquals("Bearer a2", server.takeRequest().headers["Authorization"])
    }

    @Test
    fun anUnreadableRefusalIsNotRetried() {
        server.enqueue(
            MockResponse
                .Builder()
                .code(401)
                .body("<html>")
                .build(),
        )

        assertEquals(401, get(client(), "/app/v1/game/image/tok-1"))

        assertEquals(1, server.requestCount)
    }

    private companion object {
        const val RENEWED_TOKENS =
            """{"access_token":"a2","expires_in":60,"scope":"identify","token_type":"Bearer"}"""
    }
}
