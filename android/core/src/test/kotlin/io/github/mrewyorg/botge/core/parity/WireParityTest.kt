package io.github.mrewyorg.botge.core.parity

import io.github.mrewyorg.botge.core.api.EmoteAction
import io.github.mrewyorg.botge.core.api.catalog
import io.github.mrewyorg.botge.core.api.catalogHistory
import io.github.mrewyorg.botge.core.api.changeEmotes
import io.github.mrewyorg.botge.core.api.previewCatalogRestore
import io.github.mrewyorg.botge.core.api.restoreCatalog
import io.github.mrewyorg.botge.core.api.testApi
import io.github.mrewyorg.botge.core.game.GameMessage
import io.github.mrewyorg.botge.core.game.GameParser
import io.github.mrewyorg.botge.core.internal.CoreParityBridge
import io.github.mrewyorg.botge.core.net.FakeTransport
import io.github.mrewyorg.botge.core.settings.borderColor
import io.github.mrewyorg.botge.core.settings.emotePolicy
import io.github.mrewyorg.botge.core.settings.voiceOptions
import kotlinx.coroutines.test.runTest
import uniffi.botge_client_uniffi.WatchEvent
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class WireParityTest {
    @Test
    fun apiWatchAndGameDecodersMatchAll372WireFixtures() =
        runTest {
            val transport = FakeTransport()
            val api = testApi(transport)
            transport.respond(200, wire("guilds"))
            transport.respond(200, wire("catalog-page"))
            transport.respond(200, wire("emote-changes"))
            transport.respond(200, wire("voice-settings"))
            transport.respond(200, wire("emote-settings"))
            transport.respond(200, wire("border-color"))
            transport.respond(200, wire("border-cleared"))
            transport.respond(200, wire("catalog-history"))
            transport.respond(200, wire("catalog-preview"))
            transport.respond(200, wire("catalog-restored"))

            assertEquals(2, api.guilds().size)
            assertEquals(
                "KEKW",
                api
                    .catalog("1")
                    .emotes
                    .first()
                    .name,
            )
            assertEquals(2, api.changeEmotes("1", EmoteAction.Add, listOf(KEKW, WIDE)).size)
            assertEquals("123456789012345678", api.voiceOptions("1").settings.channelId)
            assertEquals(KEKW, api.emotePolicy("1").policy.sevenTvSet)
            assertEquals(0xFF7700, api.borderColor("1")?.rgb)
            assertNull(api.borderColor("1"))
            assertEquals(4L, api.catalogHistory("1").currentRevision)
            val preview = api.previewCatalogRestore("1", 1L)
            assertEquals(5L, api.restoreCatalog("1", preview))

            val ticket = CoreParityBridge.decodeWatchTicket(wire("watch-ticket"))
            assertTrue(ticket.ticket.isNotEmpty())
            assertEquals(
                WatchEvent.Watching,
                CoreParityBridge.decodeWatchEvent(wire("watch-watching")),
            )
            assertEquals(
                WatchEvent.Changed,
                CoreParityBridge.decodeWatchEvent(wire("watch-changed")),
            )
            assertIs<WatchEvent.Error>(CoreParityBridge.decodeWatchEvent(wire("watch-error")))
            val accessToken =
                CoreParityBridge.parseActivityToken(200, wire("access-token"), 1_000_000L)
            assertTrue(accessToken.value.isNotEmpty())

            assertIs<GameMessage.State>(GameParser.message(wire("game-lobby")))
            assertIs<GameMessage.State>(GameParser.message(wire("game-round")))
            assertIs<GameMessage.State>(GameParser.message(wire("game-reveal")))
            assertEquals(GameMessage.Wrong, GameParser.message(wire("game-wrong")))
            assertIs<GameMessage.Error>(GameParser.message(wire("game-error")))
        }

    private fun wire(name: String): String = ParityFixtures.loadText("wire/$name.json")

    private companion object {
        const val KEKW = "0123456789abcdef01234567"
        const val WIDE = "abcdefghijklmnopqrstuvwxyz"
    }
}
