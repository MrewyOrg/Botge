package io.github.mrewyorg.botge.core.auth

import java.time.Duration
import java.time.Instant
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class OAuthTokensTest {
    private val tokens = OAuthTokens("secret-access", "secret-refresh", 100_000, "identify")

    @Test
    fun expiresThirtySecondsEarly() {
        assertFalse(tokens.isExpiring(Instant.ofEpochSecond(69)))
        assertTrue(tokens.isExpiring(Instant.ofEpochSecond(70)))
        assertFalse(tokens.isExpiring(Instant.ofEpochSecond(99), Duration.ZERO))
        assertTrue(tokens.isExpiring(Instant.ofEpochSecond(100), Duration.ZERO))
    }

    @Test
    fun describesWithoutSecrets() {
        val text = tokens.toString()

        assertFalse("secret" in text)
        assertTrue("identify" in text)
    }
}
