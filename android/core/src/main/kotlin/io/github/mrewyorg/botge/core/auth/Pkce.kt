package io.github.mrewyorg.botge.core.auth

import java.security.MessageDigest
import java.security.SecureRandom
import java.util.Base64

/**
 * A Proof Key for Code Exchange pair (RFC 7636) using the `S256` method.
 *
 * The verifier stays on the device until the token request; Discord receives only the challenge
 * with the authorization request.
 *
 * @property verifier The secret verifier: 43 unreserved characters (32 random bytes, base64url).
 */
public data class Pkce(
    val verifier: String,
) {
    /** `BASE64URL(SHA256(verifier))`, sent with the authorization request. */
    val challenge: String =
        base64Url(
            MessageDigest.getInstance("SHA-256").digest(verifier.toByteArray(Charsets.US_ASCII)),
        )

    /** Factories for random pairs and tokens. */
    public companion object {
        /** Random bytes in a verifier or state token. */
        private const val BYTE_COUNT = 32

        private val random = SecureRandom()

        /**
         * Creates a pair from 32 bytes of the platform's cryptographically secure generator.
         *
         * @return A new pair.
         */
        public fun random(): Pkce = Pkce(makeToken())

        /**
         * Returns 32 random bytes as unpadded base64url, also used for the OAuth `state`.
         *
         * @return The new token.
         */
        public fun makeToken(): String {
            val bytes = ByteArray(BYTE_COUNT)
            random.nextBytes(bytes)
            return base64Url(bytes)
        }

        /** Encodes [bytes] as unpadded base64url (RFC 4648, section 5). */
        internal fun base64Url(bytes: ByteArray): String =
            Base64.getUrlEncoder().withoutPadding().encodeToString(bytes)
    }
}
