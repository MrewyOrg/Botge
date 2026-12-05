package io.github.mrewyorg.botge.core.settings

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.EmotePolicy
import io.github.mrewyorg.botge.core.api.TEST_BASE_URL
import io.github.mrewyorg.botge.core.api.testApi
import io.github.mrewyorg.botge.core.net.FakeTransport
import io.github.mrewyorg.botge.core.net.text
import kotlinx.coroutines.test.runTest
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SettingsApiTest {
    private val transport = FakeTransport()
    private val api = testApi(transport)

    private val lastPath: String
        get() =
            transport.requests
                .last()
                .url
                .removePrefix("$TEST_BASE_URL/")

    @Test
    fun loadsAndSavesVoiceSettings() =
        runTest {
            val options =
                """{"voice":{"channelId":"5","statusEnabled":true,"statusEmoji":"🎮"},""" +
                    """"channels":[{"id":"4","name":"Lounge"}]}"""
            transport.respond(200, options)
            transport.respond(200, options)

            val loaded = api.voiceOptions("9")
            assertEquals("settings", lastPath)
            assertEquals(VoiceSettings("5", isStatusEnabled = true, status = "🎮"), loaded.settings)
            assertEquals(listOf("4", "5"), loaded.choices("Gone").map(VoiceChannel::id))
            assertEquals("Gone", loaded.choices("Gone").last().name)

            api.saveVoice("9", VoiceSettings("4", isStatusEnabled = false, status = "  "))
            assertEquals("settings/voice", lastPath)
            assertEquals(
                """{"guildId":"9","voice":{"channelId":"4","statusEnabled":false,""" +
                    """"statusEmoji":null}}""",
                transport.requests.last().text,
            )
        }

    @Test
    fun refusesInvalidStatusText() =
        runTest {
            for (status in listOf(
                "a".repeat(MAX_STATUS_BYTES + 1),
                "é".repeat(65),
                "line\nbreak",
            )) {
                val settings = VoiceSettings(status = status)
                assertFalse(settings.isStatusValid, status)
                assertFailsWith<ApiError.Rejected> { api.saveVoice("9", settings) }
            }
            assertTrue(VoiceSettings(status = "a".repeat(MAX_STATUS_BYTES)).isStatusValid)
            assertTrue(transport.requests.isEmpty())
            val options = VoiceOptions(VoiceSettings(), listOf(VoiceChannel("1", "A")))
            assertEquals(options.channels, options.choices("Gone"))
        }

    @Test
    fun loadsAndSavesTheEmotePolicy() =
        runTest {
            val body =
                """{"sevenTvSet":"$SET","allowEveryone":false,"allowedRoles":["r2","r9"],""" +
                    """"roles":[{"id":"r1","name":"Mods"},{"id":"r2","name":"VIP"}]}"""
            transport.respond(200, body)
            transport.respond(200, body)

            val options = api.emotePolicy("9")
            assertEquals("settings/emotes/read", lastPath)
            assertEquals(
                EmotePolicy(SET, allowsEveryone = false, listOf("r2", "r9")),
                options.policy,
            )
            assertEquals(
                listOf("Mods", "VIP", "Gone"),
                options.choices("Gone").map(GuildRole::name),
            )

            api.saveEmotePolicy("9", EmotePolicy(" $SET ", allowsEveryone = true, listOf("r1")))
            assertEquals("settings/emotes", lastPath)
            assertEquals(
                """{"guildId":"9","emotes":{"sevenTvSet":"$SET","allowEveryone":true,""" +
                    """"allowedRoles":["r1"]}}""",
                transport.requests.last().text,
            )
        }

    @Test
    fun validatesAndTogglesPolicies() =
        runTest {
            assertTrue(EmotePolicy(" ").isValid)
            assertNull(EmotePolicy(" ").normalized.sevenTvSet)
            assertFalse(EmotePolicy("bad").isSevenTvSetValid)
            assertFailsWith<ApiError.Rejected> { api.saveEmotePolicy("9", EmotePolicy("bad")) }
            val full = EmotePolicy(allowedRoleIds = List(MAX_ROLES) { "r$it" })
            assertTrue(full.isValid)
            assertFalse(full.copy(allowedRoleIds = full.allowedRoleIds + "x").isValid)
            assertNull(full.toggling("x"))
            assertEquals(MAX_ROLES - 1, full.toggling("r0")?.allowedRoleIds?.size)
            assertEquals(listOf("a"), EmotePolicy().toggling("a")?.allowedRoleIds)
            assertTrue(transport.requests.isEmpty())
        }

    @Test
    fun loadsSavesAndClearsTheBorder() =
        runTest {
            transport.respond(200, """{"color":"00ff80"}""")
            transport.respond(200, """{"color":"FF0000"}""")
            transport.respond(200, """{"color":""}""")
            transport.respond(200, """{"color":"nope"}""")

            assertEquals(BorderColor(0x00FF80), api.borderColor("9"))
            assertEquals("settings/border/read", lastPath)
            assertEquals(BorderColor(0xFF0000), api.saveBorderColor("9", BorderColor(0xFF0000)))
            assertEquals("""{"guildId":"9","color":"FF0000"}""", transport.requests.last().text)
            assertNull(api.saveBorderColor("9", null))
            assertEquals("""{"guildId":"9","color":""}""", transport.requests.last().text)
            assertFailsWith<ApiError.MalformedResponse> { api.borderColor("9") }
        }

    @Test
    fun parsesBorderColors() {
        val color = BorderColor.parse("#0a7BcD")
        assertEquals(BorderColor(0x0A7BCD), color)
        assertEquals("0A7BCD", color?.hex)
        assertEquals(listOf(0x0A, 0x7B, 0xCD), listOf(color?.red, color?.green, color?.blue))
        assertEquals("FFFFFF", BorderColor.WHITE.hex)
        assertEquals("000001", BorderColor(1).hex)
        assertEquals(BorderColor(1).hashCode(), BorderColor(1).hashCode())
        assertTrue("1" in BorderColor(1).toString())
        for (text in listOf("", "12345", "1234567", "GGGGGG", "##123456", "12 456")) {
            assertNull(BorderColor.parse(text), text)
        }
        assertFailsWith<IllegalArgumentException> { BorderColor(0x1000000) }
        assertFailsWith<IllegalArgumentException> { BorderColor(-1) }
    }

    private companion object {
        const val SET = "01ARZ3NDEKTSV4RRFFQ69G5FAV"
    }
}
