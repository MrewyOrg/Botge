package io.github.mrewyorg.botge.core.config

import uniffi.botge_client_uniffi.BotgeCoreException
import uniffi.botge_client_uniffi.ServerUrlPolicy
import uniffi.botge_client_uniffi.normalizeApiBaseUrl
import uniffi.botge_client_uniffi.validateSnowflake
import java.net.URI
import java.net.URISyntaxException

/**
 * Deployment values compiled into the app from Gradle properties.
 *
 * The app talks to exactly one Botge deployment. Forks set their own values in
 * `android/botge.local.properties`; nothing here is entered at run time.
 *
 * @property apiBaseUrl Botge app API base URL without a trailing slash, for example
 *   `https://botge.example.com/botge-api/app/v1`.
 * @property discordApplicationId Discord application (client) ID used for OAuth and the callback
 *   URL scheme.
 */
public data class AppConfiguration(
    val apiBaseUrl: String,
    val discordApplicationId: String,
) {
    /** Validation of deployment values. */
    public companion object {
        /** Loopback, private (RFC 1918) and link-local IPv4 prefixes, except `172.16.0.0/12`. */
        private val LOCAL_IPV4_PREFIXES = listOf("10.", "127.", "169.254.", "192.168.")

        /** Second octets of the private `172.16.0.0/12` range. */
        private val PRIVATE_BLOCK_SECOND_OCTETS = 16..31

        /** First octet of the private `172.16.0.0/12` range. */
        private const val PRIVATE_BLOCK_FIRST_OCTET = 172

        /** Number of dot-separated octets in an IPv4 address. */
        private const val IPV4_OCTET_COUNT = 4

        /** Largest value of an IPv4 octet. */
        private const val MAX_OCTET = 255

        /**
         * Validates deployment values.
         *
         * The API URL must use HTTPS. Debug builds may also use plain HTTP to loopback and local
         * network hosts; release builds never do, since requests carry the user's Discord token.
         * The application ID must be a Discord snowflake: 17 to 20 decimal digits.
         *
         * @param apiBaseUrl The API base URL text.
         * @param discordApplicationId The application ID text.
         * @param allowsLocalHttp Whether plain HTTP to a local network host is accepted.
         * @return The validated configuration.
         * @throws InvalidConfigurationException when a value is missing or malformed.
         */
        public fun from(
            apiBaseUrl: String?,
            discordApplicationId: String?,
            allowsLocalHttp: Boolean,
        ): AppConfiguration {
            val urlText = apiBaseUrl?.trim().orEmpty()
            if (urlText.isEmpty()) {
                throw InvalidConfigurationException(ConfigurationError.MissingApiBaseUrl)
            }
            val normalizedUrl = normalizeDeploymentUrl(urlText, allowsLocalHttp)

            val rawId = discordApplicationId?.trim().orEmpty()
            if (rawId.isEmpty()) {
                throw InvalidConfigurationException(ConfigurationError.MissingApplicationId)
            }
            val validatedId =
                try {
                    validateSnowflake(rawId, "application ID")
                } catch (_: BotgeCoreException) {
                    throw InvalidConfigurationException(ConfigurationError.InvalidApplicationId)
                }

            return AppConfiguration(normalizedUrl, validatedId)
        }

        /**
         * Returns whether [text] is a Discord snowflake ID: 17 to 20 ASCII digits.
         *
         * @param text The candidate ID.
         * @return Whether the text is a snowflake.
         */
        public fun isSnowflake(text: String): Boolean {
            if (text != text.trim() || text.isEmpty()) {
                return false
            }
            return try {
                validateSnowflake(text, "snowflake")
                true
            } catch (_: BotgeCoreException) {
                false
            }
        }

        private fun normalizeDeploymentUrl(
            text: String,
            allowsLocalHttp: Boolean,
        ): String {
            val parsedHost =
                try {
                    URI(text).host
                } catch (_: URISyntaxException) {
                    null
                }
            val strict =
                if (!parsedHost.isNullOrEmpty()) {
                    try {
                        normalizeApiBaseUrl(text, ServerUrlPolicy.STRICT).baseUrl
                    } catch (_: BotgeCoreException) {
                        null
                    }
                } else {
                    null
                }
            if (strict != null && (allowsLocalHttp || strict.startsWith("https://"))) {
                return strict
            }
            if (allowsLocalHttp && isLocalHttpUri(text)) {
                return text.trimEnd('/')
            }
            throw InvalidConfigurationException(ConfigurationError.InvalidApiBaseUrl)
        }

        private fun isLocalHttpUri(text: String): Boolean {
            val uri =
                try {
                    URI(text)
                } catch (_: URISyntaxException) {
                    return false
                }
            val host = uri.host
            return uri.scheme == "http" &&
                !host.isNullOrEmpty() &&
                isLocalNetwork(host) &&
                uri.rawQuery == null &&
                uri.rawFragment == null &&
                uri.rawUserInfo == null
        }

        /**
         * Whether plain HTTP to [host] stays on this device or the local network.
         *
         * Accepts loopback names, `.local` mDNS names and private or link-local IPv4 addresses,
         * which include the emulator's `10.0.2.2` alias for the computer running it.
         */
        private fun isLocalNetwork(host: String): Boolean {
            val parts = host.split('.')
            val octets =
                parts.mapNotNull {
                    it.toIntOrNull()?.takeIf { value ->
                        value in 0..MAX_OCTET
                    }
                }
            val isIpv4 = parts.size == IPV4_OCTET_COUNT && octets.size == IPV4_OCTET_COUNT
            val isPrivateIpv4 = isIpv4 && LOCAL_IPV4_PREFIXES.any { host.startsWith(it) }
            val isPrivateBlock =
                isIpv4 &&
                    octets[0] == PRIVATE_BLOCK_FIRST_OCTET &&
                    octets[1] in PRIVATE_BLOCK_SECOND_OCTETS
            val isLocalName = host in setOf("localhost", "[::1]") || host.endsWith(".local")
            return isLocalName || isPrivateIpv4 || isPrivateBlock
        }
    }
}
