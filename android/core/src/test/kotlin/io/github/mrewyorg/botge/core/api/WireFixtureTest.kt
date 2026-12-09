package io.github.mrewyorg.botge.core.api

import io.github.mrewyorg.botge.core.game.GameMessage
import io.github.mrewyorg.botge.core.game.GameParser
import io.github.mrewyorg.botge.core.game.GamePhase
import io.github.mrewyorg.botge.core.game.GameTicket
import io.github.mrewyorg.botge.core.settings.BorderResponse
import io.github.mrewyorg.botge.core.settings.PolicyResponse
import io.github.mrewyorg.botge.core.settings.VoiceOptions
import io.github.mrewyorg.botge.core.settings.borderColor
import io.github.mrewyorg.botge.core.settings.options
import kotlinx.serialization.builtins.ListSerializer
import java.nio.file.Files
import java.nio.file.Path
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class WireFixtureTest {
    @Test
    fun catalogPageMatchesTheServerCatalog() {
        val catalog = apiJson.decodeFromString(Catalog.serializer(), text("catalog-page"))
        assertTrue(catalog.canManageEmotes)
        assertFalse(catalog.canComposeDiscovery)
        val kekw = catalog.emotes.first()
        assertEquals("KEKW", kekw.name)
        assertEquals("7TV", kekw.source)
        assertTrue(kekw.isAdded)
        assertTrue(kekw.isAnimated)
        assertFalse(kekw.isOverlay)
        assertEquals("KEKW", kekw.composeToken)
        assertEquals(KEKW, kekw.sevenTvId)
        assertEquals(listOf("laugh", "frog"), kekw.tags)
        assertEquals("/7tv-cdn/emote/$KEKW/4x.webp", kekw.preview)
        val wide = catalog.emotes.last()
        assertEquals("wide pepe", wide.name)
        assertFalse(wide.isAdded)
        assertTrue(wide.isOverlay)
        assertNull(wide.composeToken)
        assertNull(wide.preview)
        assertEquals(WIDE, wide.sevenTvId)
    }

    @Test
    fun settingsMatchTheResponseTypes() {
        val voice = apiJson.decodeFromString(VoiceOptions.serializer(), text("voice-settings"))
        assertEquals("123456789012345678", voice.settings.channelId)
        assertFalse(voice.settings.isStatusEnabled)
        assertEquals("🌴", voice.settings.status)
        assertEquals(listOf("General", "Stage"), voice.channels.map { it.name })

        val policy = apiJson.decodeFromString(PolicyResponse.serializer(), text("emote-settings"))
        val options = policy.options
        assertEquals(KEKW, options.policy.sevenTvSet)
        assertFalse(options.policy.allowsEveryone)
        assertEquals(listOf(ROLE), options.policy.allowedRoleIds)
        assertEquals(listOf("Emote Manager", "Moderator"), options.roles.map { it.name })

        val border = apiJson.decodeFromString(BorderResponse.serializer(), text("border-color"))
        assertEquals(0xFF7700, border.borderColor?.rgb)
        val cleared =
            apiJson.decodeFromString(BorderResponse.serializer(), text("border-cleared"))
        assertNull(cleared.borderColor)
    }

    @Test
    fun gameMessagesMatchTheRoomConnection() {
        val lobby = state("game-lobby")
        assertEquals(GamePhase.Lobby, lobby.phase)
        assertTrue(lobby.notice.orEmpty().contains("at least 10"))
        assertEquals(20_000, lobby.roundMillis)
        val round = state("game-round")
        assertEquals(GamePhase.Round, round.phase)
        assertEquals("K__W", round.hint)
        assertEquals("cat", round.guesses.single().text)
        assertEquals(5_000, round.remainingMillis)
        assertEquals(2, round.round)
        val reveal = state("game-reveal")
        assertEquals(GamePhase.Reveal, reveal.phase)
        assertEquals("KEKW", reveal.answer)
        assertEquals("42", reveal.winner)
        assertEquals(3, reveal.points)
        assertEquals(GameMessage.Wrong, GameParser.message(text("game-wrong")))
        val error = GameParser.message(text("game-error")) as GameMessage.Error
        assertEquals("Could not join the game. Reopen it to try again.", error.message)
        val ticket = apiJson.decodeFromString(GameTicket.serializer(), text("game-ticket"))
        assertEquals("golden-game-ticket", ticket.ticket)
        assertEquals("42", ticket.userId)
    }

    @Test
    fun historyAndPreviewMatchTheirTypes() {
        val history =
            apiJson.decodeFromString(CatalogHistory.serializer(), text("catalog-history"))
        assertEquals(4, history.currentRevision)
        assertEquals(
            "restored",
            history.revisions
                .first()
                .edit
                .type,
        )
        assertEquals(
            1,
            history.revisions
                .first()
                .edit
                .revision,
        )
        assertEquals("KEKW", history.revisions[3].edit.name)
        assertNull(history.revisions.last().actorId)
        assertEquals(
            "baseline",
            history.revisions
                .last()
                .edit
                .type,
        )

        val preview =
            apiJson.decodeFromString(
                CatalogRestorePreview.serializer(),
                text("catalog-preview"),
            )
        assertEquals(listOf("Wave"), preview.added)
        assertEquals(listOf("KEKW"), preview.removed)
        assertEquals(listOf("peepo"), preview.updated)
        assertTrue(preview.orderChanged)
        assertNull(preview.restoredSettings.sevenTvSet)
        assertTrue(preview.restoredSettings.allowsEveryone)
        assertTrue(preview.hasChanges)

        val restored =
            apiJson.decodeFromString(CatalogRestoreResult.serializer(), text("catalog-restored"))
        assertEquals(5, restored.currentRevision)
    }

    @Test
    fun guildsAndEmoteChangesMatchTheirTypes() {
        val guilds = apiJson.decodeFromString(SharedGuildList.serializer(), text("guilds"))
        assertTrue(guilds.guilds.first().isAdministrator)
        assertTrue(
            guilds.guilds
                .first()
                .icon
                .orEmpty()
                .startsWith("https://cdn.discordapp.com/"),
        )
        assertNull(guilds.guilds.last().icon)
        assertFalse(guilds.guilds.last().isAdministrator)

        val changes =
            apiJson.decodeFromString(
                ListSerializer(EmoteChange.serializer()),
                text("emote-changes"),
            )
        assertTrue(changes.first().succeeded)
        assertEquals(KEKW, changes.first().emoteId)
        assertFalse(changes.last().succeeded)
        assertEquals("That name is already used.", changes.last().message)
    }

    private fun state(name: String) = (GameParser.message(text(name)) as GameMessage.State).state

    private companion object {
        const val KEKW = "0123456789abcdef01234567"
        const val WIDE = "abcdefghijklmnopqrstuvwxyz"
        const val ROLE = "323456789012345678"

        fun text(name: String): String {
            var directory = Path.of("").toAbsolutePath()
            while (!Files.isRegularFile(directory.resolve("Cargo.toml"))) {
                directory = directory.parent ?: error("Cargo.toml was not found above $directory")
            }
            return Files.readString(directory.resolve("tests/fixtures/wire/$name.json"))
        }
    }
}
