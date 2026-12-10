package io.github.mrewyorg.botge.core.auth

import io.github.mrewyorg.botge.core.net.FakeTransport
import io.github.mrewyorg.botge.core.net.text
import kotlinx.coroutines.async
import kotlinx.coroutines.awaitAll
import kotlinx.coroutines.test.runTest
import java.time.Instant
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class AuthSessionTest {
    private val oauth = DiscordOAuth("123456789012345678")
    private val transport = FakeTransport()
    private val store = MemorySecretStore()
    private var now = Instant.ofEpochSecond(1_000)

    private fun session() = AuthSession(oauth, transport, store) { now }

    private fun tokenBody(
        access: String,
        refresh: String? = "r-$access",
        expiresIn: Int = 3_600,
    ): String {
        val refreshField = refresh?.let { ""","refresh_token":"$it"""" }.orEmpty()
        return """{"access_token":"$access","expires_in":$expiresIn,"scope":"identify",""" +
            """"token_type":"Bearer"$refreshField}"""
    }

    @Test
    fun signsInAndPersistsTokens() =
        runTest {
            val session = session()
            assertFalse(session.isSignedIn.value)
            transport.respond(200, tokenBody("a1"))

            session.signIn("code", Pkce("v"))

            assertTrue(session.isSignedIn.value)
            assertEquals("a1", session.accessToken())
            assertTrue("code=code" in transport.requests.single().text)
            assertTrue(session().isSignedIn.value, "a new session restores the saved tokens")
        }

    @Test
    fun accessTokenWithoutTokensSignsOut() =
        runTest {
            assertFailsWith<SignedOutException> { session().accessToken() }
            assertFailsWith<SignedOutException> { session().renew() }
        }

    @Test
    fun renewsExpiringTokensOnceForConcurrentCallers() =
        runTest {
            val session = session()
            transport.respond(200, tokenBody("a1", expiresIn = 60))
            session.signIn("code", Pkce("v"))
            now = now.plusSeconds(45)
            transport.respond(200, tokenBody("a2"))

            val results = List(3) { async { session.accessToken() } }.awaitAll()

            assertEquals(listOf("a2", "a2", "a2"), results)
            assertEquals(2, transport.requests.size)
            assertTrue("refresh_token=r-a1" in transport.requests.last().text)
        }

    @Test
    fun rejectedRefreshSignsOut() =
        runTest {
            val session = session()
            transport.respond(200, tokenBody("a1"))
            session.signIn("code", Pkce("v"))
            transport.respond(400, """{"error":"invalid_grant"}""")

            assertFailsWith<SignedOutException> { session.renew() }

            assertFalse(session.isSignedIn.value)
            assertNull(store.read(AuthSession.TOKEN_KEY))
        }

    @Test
    fun rateLimitedRefreshKeepsTheRefreshToken() =
        runTest {
            val session = session()
            transport.respond(200, tokenBody("a1"))
            session.signIn("code", Pkce("v"))
            transport.respond(429, """{"message":"You are being rate limited.","retry_after":1}""")

            assertFailsWith<LoginFailure.Network> { session.renew() }

            assertTrue(session.isSignedIn.value)
            assertNotNull(store.read(AuthSession.TOKEN_KEY))
            transport.respond(200, tokenBody("a2"))
            assertEquals("a2", session.renew().accessToken)
            assertTrue("refresh_token=r-a1" in transport.requests.last().text)
        }

    @Test
    fun unsavedRenewalStaysInMemory() =
        runTest {
            val flaky = FlakyStore()
            val session = AuthSession(oauth, transport, flaky) { now }
            transport.respond(200, tokenBody("a1"))
            session.signIn("code", Pkce("v"))
            flaky.failsWrites = true
            transport.respond(200, tokenBody("a2"))

            assertFailsWith<SecretStoreException> { session.renew() }

            // Discord may have spent r-a1, so the renewed pair is used without another refresh.
            assertTrue(session.isSignedIn.value)
            assertEquals("a2", session.accessToken())
            assertEquals(2, transport.requests.size)
        }

    @Test
    fun failedDeleteAtSignOutKeepsTheUserSignedIn() =
        runTest {
            val flaky = FlakyStore()
            val session = AuthSession(oauth, transport, flaky) { now }
            transport.respond(200, tokenBody("a1"))
            session.signIn("code", Pkce("v"))
            flaky.failsDeletes = true

            assertFailsWith<SecretStoreException> { session.signOut() }

            // Nothing was forgotten or revoked, so this run and the next agree.
            assertTrue(session.isSignedIn.value)
            assertEquals("a1", session.accessToken())
            assertEquals(1, transport.requests.size)
            assertTrue(AuthSession(oauth, transport, flaky) { now }.isSignedIn.value)
            flaky.failsDeletes = false
            transport.respond(200, "")
            session.signOut()
            assertFalse(session.isSignedIn.value)
            assertFalse(AuthSession(oauth, transport, flaky) { now }.isSignedIn.value)
        }

    @Test
    fun rejectedRefreshSignsOutEvenWhenTheDeleteFails() =
        runTest {
            val flaky = FlakyStore()
            val session = AuthSession(oauth, transport, flaky) { now }
            transport.respond(200, tokenBody("a1"))
            session.signIn("code", Pkce("v"))
            flaky.failsDeletes = true
            transport.respond(400, """{"error":"invalid_grant"}""")

            assertFailsWith<SignedOutException> { session.renew() }

            assertFalse(session.isSignedIn.value)
        }

    @Test
    fun missingRefreshTokenSignsOut() =
        runTest {
            val session = session()
            transport.respond(200, tokenBody("a1", refresh = null))
            session.signIn("code", Pkce("v"))

            assertFailsWith<SignedOutException> { session.renew() }
            assertFalse(session.isSignedIn.value)
        }

    @Test
    fun offlineRenewalKeepsTokens() =
        runTest {
            val session = session()
            transport.respond(200, tokenBody("a1"))
            session.signIn("code", Pkce("v"))
            transport.fail()

            assertFailsWith<LoginFailure.Network> { session.renew() }
            assertTrue(session.isSignedIn.value)
        }

    @Test
    fun signOutRevokesBestEffort() =
        runTest {
            val session = session()
            transport.respond(200, tokenBody("a1"))
            session.signIn("code", Pkce("v"))
            transport.fail()

            session.signOut()

            assertFalse(session.isSignedIn.value)
            assertTrue("token=a1" in transport.requests.last().text)
            session.signOut()
            assertEquals(2, transport.requests.size, "signing out twice sends no second revoke")
        }

    @Test
    fun signOutReportsRevokeAnswers() =
        runTest {
            val session = session()
            transport.respond(200, tokenBody("a1"))
            session.signIn("code", Pkce("v"))
            transport.respond(200, "")

            session.signOut()

            assertNull(store.read(AuthSession.TOKEN_KEY))
        }

    @Test
    fun discardsUnreadableSavedTokens() {
        store.write("not json".toByteArray(), AuthSession.TOKEN_KEY)
        assertFalse(session().isSignedIn.value)

        store.write("""{"accessToken":1}""".toByteArray(), AuthSession.TOKEN_KEY)
        assertFalse(session().isSignedIn.value)

        val broken =
            object : SecretStore {
                override fun read(key: String): ByteArray = throw SecretStoreException("locked")

                override fun write(
                    value: ByteArray,
                    key: String,
                ) = Unit

                override fun delete(key: String) = Unit
            }
        assertFalse(AuthSession(oauth, transport, broken).isSignedIn.value)
        assertNotNull(SecretStoreException("x", IllegalStateException()).cause)
    }
}
