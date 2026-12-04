package io.github.mrewyorg.botge.core.config

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class AppConfigurationTest {
    private val id = "123456789012345678"

    private fun failure(
        url: String?,
        app: String? = id,
        local: Boolean = false,
    ): ConfigurationError =
        assertFailsWith<InvalidConfigurationException> {
            AppConfiguration.from(
                url,
                app,
                local,
            )
        }.error

    @Test
    fun acceptsHttpsAndTrimsTrailingSlash() {
        val configuration =
            AppConfiguration.from(
                " https://botge.example.com/botge-api/app/v1/ ",
                " $id ",
                false,
            )

        assertEquals("https://botge.example.com/botge-api/app/v1", configuration.apiBaseUrl)
        assertEquals(id, configuration.discordApplicationId)
    }

    @Test
    fun rejectsMissingAndMalformedUrls() {
        assertEquals(ConfigurationError.MissingApiBaseUrl, failure(null))
        assertEquals(ConfigurationError.MissingApiBaseUrl, failure("  "))
        assertEquals(ConfigurationError.InvalidApiBaseUrl, failure("not a url"))
        assertEquals(ConfigurationError.InvalidApiBaseUrl, failure("ftp://example.com"))
        assertEquals(ConfigurationError.InvalidApiBaseUrl, failure("https://example.com/?a=b"))
        assertEquals(ConfigurationError.InvalidApiBaseUrl, failure("https://example.com/#top"))
        assertEquals(ConfigurationError.InvalidApiBaseUrl, failure("https://user@example.com"))
        assertEquals(ConfigurationError.InvalidApiBaseUrl, failure("https:///path"))
        assertEquals(
            ConfigurationError.InvalidApiBaseUrl,
            failure("http://example.com", local = true),
        )
        assertEquals(ConfigurationError.InvalidApiBaseUrl, failure("http://192.168.1.2"))
    }

    @Test
    fun allowsLocalHttpOnlyWhenEnabled() {
        val hosts =
            listOf(
                "localhost",
                "[::1]",
                "botge.local",
                "10.0.2.2",
                "127.0.0.1",
                "169.254.1.1",
                "192.168.1.20",
                "172.16.0.1",
                "172.31.255.255",
            )
        hosts.forEach { host -> AppConfiguration.from("http://$host:8080/app/v1", id, true) }

        listOf(
            "172.32.0.1",
            "172.15.0.1",
            "8.8.8.8",
            "1.2.3",
            "10.0.0.256",
            "example.com",
        ).forEach { host ->
            assertEquals(
                ConfigurationError.InvalidApiBaseUrl,
                failure("http://$host/app/v1", local = true),
                host,
            )
        }
    }

    @Test
    fun validatesApplicationId() {
        val url = "https://example.com"
        assertEquals(ConfigurationError.MissingApplicationId, failure(url, null))
        assertEquals(ConfigurationError.MissingApplicationId, failure(url, " "))
        assertEquals(ConfigurationError.InvalidApplicationId, failure(url, "abc"))
        assertTrue(AppConfiguration.isSnowflake("12345678901234567"))
        assertTrue(AppConfiguration.isSnowflake("12345678901234567890"))
        assertFalse(AppConfiguration.isSnowflake("1234567890123456"))
        assertFalse(AppConfiguration.isSnowflake("123456789012345678901"))
        assertFalse(AppConfiguration.isSnowflake("12345678901234567٣"))
    }
}
