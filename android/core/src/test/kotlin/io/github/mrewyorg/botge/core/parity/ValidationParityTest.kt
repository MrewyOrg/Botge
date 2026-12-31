package io.github.mrewyorg.botge.core.parity

import io.github.mrewyorg.botge.core.api.testApi
import io.github.mrewyorg.botge.core.config.AppConfiguration
import io.github.mrewyorg.botge.core.config.InvalidConfigurationException
import io.github.mrewyorg.botge.core.emotes.EmoteImageUrl
import io.github.mrewyorg.botge.core.emotes.SevenTvId
import io.github.mrewyorg.botge.core.game.GameClient
import io.github.mrewyorg.botge.core.game.GamePhase
import io.github.mrewyorg.botge.core.game.GameRoomCode
import io.github.mrewyorg.botge.core.game.GameState
import io.github.mrewyorg.botge.core.game.MessageSocket
import io.github.mrewyorg.botge.core.game.formatHintSlots
import io.github.mrewyorg.botge.core.game.limitedGuess
import io.github.mrewyorg.botge.core.internal.CoreParityBridge
import io.github.mrewyorg.botge.core.net.FakeTransport
import io.github.mrewyorg.botge.core.settings.BorderColor
import kotlinx.serialization.json.JsonNull
import kotlinx.serialization.json.jsonObject
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNull

class ValidationParityTest {
    private val vectors = ParityFixtures.loadObject("parity/validation-vectors.json")

    @Test
    fun sevenTvIdsAndUrlsMatchParityVectors() {
        for (item in vectors.arr("sevenTvIds")) {
            val entry = item.jsonObject
            assertEquals(entry.bool("valid"), SevenTvId.isValid(entry.str("id")))
        }
        for (item in vectors.arr("sevenTvUrls")) {
            val entry = item.jsonObject
            assertEquals(entry.optStr("expectedId"), SevenTvId.fromUrl(entry.str("url")))
        }
    }

    @Test
    fun snowflakesMatchParityVectors() {
        for (item in vectors.arr("snowflakes")) {
            val entry = item.jsonObject
            val raw = entry.str("raw")
            if (entry.bool("valid")) {
                val cfg = AppConfiguration.from("https://botge.example.com", raw, false)
                assertEquals(entry.optStr("trimmed"), cfg.discordApplicationId)
            } else {
                assertFailsWith<InvalidConfigurationException> {
                    AppConfiguration.from("https://botge.example.com", raw, false)
                }
            }
        }
    }

    @Test
    fun serverUrlsAndBordersMatchParityVectors() {
        val urls = vectors.obj("serverUrls")
        for (item in urls.arr("strict")) {
            val entry = item.jsonObject
            val raw = entry.str("raw")
            val expected = entry.optStr("expected")
            if (expected != null) {
                val cfg = AppConfiguration.from(raw, "123456789012345678", allowsLocalHttp = true)
                assertEquals(expected, cfg.apiBaseUrl)
            } else {
                assertFailsWith<InvalidConfigurationException> {
                    AppConfiguration.from(raw, "123456789012345678", allowsLocalHttp = true)
                }
            }
        }
        for (item in urls.arr("extension")) {
            val entry = item.jsonObject
            val actual = CoreParityBridge.normalizeExtensionUrl(entry.str("raw"))
            val expected = entry["expected"]
            if (expected == null || expected is JsonNull) {
                assertNull(actual)
            } else {
                val obj = expected.jsonObject
                assertEquals(obj.str("baseUrl"), actual?.baseUrl)
                assertEquals(obj.str("originPattern"), actual?.originPattern)
            }
        }
        for (item in vectors.arr("borderHexes")) {
            val entry = item.jsonObject
            val raw = entry.str("raw")
            assertEquals(entry.optStr("expected"), BorderColor.normalize(raw))
            assertEquals(entry.optStr("cssHex"), BorderColor.cssHex(raw))
            val parsed = BorderColor.parse(raw.trim())
            if (entry.optStr("cssHex") == null) {
                assertNull(parsed)
            } else {
                assertEquals(entry.optStr("expected"), parsed?.hex)
            }
        }
    }

    @Test
    fun tokensAndCdnUrlsMatchParityVectors() {
        for (item in vectors.arr("bearerTokens")) {
            val entry = item.jsonObject
            assertEquals(entry.bool("valid"), CoreParityBridge.isValidBearer(entry.str("raw")))
        }
        for (item in vectors.arr("composeTokens")) {
            val entry = item.jsonObject
            assertEquals(
                entry.bool("valid"),
                CoreParityBridge.isValidComposeToken(entry.str("token")),
            )
        }
        val gameClient =
            GameClient(testApi(FakeTransport())) {
                object : MessageSocket {
                    override suspend fun send(text: String) = Unit

                    override suspend fun receive(): String = ""

                    override fun close() = Unit
                }
            }
        for (item in vectors.arr("gameImageTokens")) {
            val entry = item.jsonObject
            assertEquals(entry.bool("valid"), gameClient.imageUrl(entry.str("token")) != null)
        }
        val cdn = vectors.obj("cdnUrls")
        for (item in cdn.arr("preserveExtension")) {
            val entry = item.jsonObject
            val path = entry.str("path")
            val expected =
                if (path.substringBefore('?').endsWith(".avif", ignoreCase = true)) {
                    null
                } else {
                    entry.optStr("expected")
                }
            assertEquals(expected, EmoteImageUrl.url(path))
        }
        for (item in cdn.arr("forceGifOrPng")) {
            val entry = item.jsonObject
            assertEquals(
                entry.optStr("expected"),
                EmoteImageUrl.compatibleUrl(entry.str("path"), entry.bool("animated")),
            )
        }
    }

    @Test
    fun roomCodesAndGuessLimitsMatchParityVectors() {
        val rooms = vectors.obj("roomCodes")
        for (item in rooms.arr("parse")) {
            val entry = item.jsonObject
            val parsed = GameRoomCode.parse(entry.str("raw"))
            assertEquals(entry.optStr("code"), parsed?.code)
            assertEquals(entry.optStr("instanceId"), parsed?.instanceId)
        }
        for (item in rooms.arr("fromBytes")) {
            val entry = item.jsonObject
            val bytes = entry.arr("bytes").map { it.toString().toInt().toByte() }.toByteArray()
            val room = GameRoomCode.fromRandomBytes(bytes)
            assertEquals(entry.str("code"), room.code)
            assertEquals(entry.str("instanceId"), room.instanceId)
        }
        for (item in vectors.arr("guessLimits")) {
            val entry = item.jsonObject
            val phase =
                if (entry.str("phase") == "round") GamePhase.Round else GamePhase.Reveal
            val hint = entry.optStr("hint")
            val typed = entry.str("typed")
            assertEquals(entry.str("expected"), GameState(phase, hint = hint).limitedGuess(typed))
            assertEquals(entry.str("formattedHint"), formatHintSlots(hint))
        }
    }
}
