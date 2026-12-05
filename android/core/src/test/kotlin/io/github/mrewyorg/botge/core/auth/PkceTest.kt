package io.github.mrewyorg.botge.core.auth

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotEquals
import kotlin.test.assertTrue

class PkceTest {
    @Test
    fun derivesTheRfc7636Challenge() {
        // RFC 7636, Appendix B.
        val pkce = Pkce("dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk")

        assertEquals("E9Melhoa2OwvFrEMTJguCHaoeK1t8URWbuGJSstw-cM", pkce.challenge)
    }

    @Test
    fun randomPairsAreUnreservedAndDistinct() {
        val first = Pkce.random()
        val second = Pkce.random()

        assertEquals(43, first.verifier.length)
        assertTrue(first.verifier.all { it.isLetterOrDigit() || it == '-' || it == '_' })
        assertNotEquals(first.verifier, second.verifier)
        assertNotEquals(Pkce.makeToken(), Pkce.makeToken())
    }
}
