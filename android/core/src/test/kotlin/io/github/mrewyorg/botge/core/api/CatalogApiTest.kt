package io.github.mrewyorg.botge.core.api

import io.github.mrewyorg.botge.core.auth.AuthSession
import io.github.mrewyorg.botge.core.auth.DiscordOAuth
import io.github.mrewyorg.botge.core.auth.MemorySecretStore
import io.github.mrewyorg.botge.core.auth.OAuthTokens
import io.github.mrewyorg.botge.core.discovery.resolving
import io.github.mrewyorg.botge.core.net.FakeTransport
import io.github.mrewyorg.botge.core.net.text
import kotlinx.coroutines.test.runTest
import kotlinx.serialization.json.Json
import java.time.Instant
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class CatalogApiTest {
    private val transport = FakeTransport()
    private val now = Instant.ofEpochSecond(1_000)

    private val lastPath: String
        get() =
            transport.requests
                .last()
                .url
                .removePrefix("https://botge.test/app/v1/")

    private fun api(): BotgeApi {
        val store = MemorySecretStore()
        val tokens = OAuthTokens("a1", "r1", now.plusSeconds(3_600).toEpochMilli(), "identify")
        store.write(
            Json.encodeToString(OAuthTokens.serializer(), tokens).toByteArray(),
            AuthSession.TOKEN_KEY,
        )
        val session = AuthSession(DiscordOAuth("123456789012345678"), transport, store) { now }
        return BotgeApi("https://botge.test/app/v1", session, transport)
    }

    @Test
    fun loadsTheCatalogWithDefaults() =
        runTest {
            transport.respond(
                200,
                """{"emotes":[{"name":"KEKW","source":"7TV",""" +
                    """"image":"/7tv-cdn/emote/$ID/2x.webp",""" +
                    """"animated":true,"sevenTVId":"$ID","added":true,""" +
                    """"composeToken":"KEKW",""" +
                    """"tags":["lol"],"overlaying":true,""" +
                    """"preview":"/7tv-cdn/emote/$ID/4x.webp"},""" +
                    """{"name":"Old","source":"7TV","image":"/7tv-cdn/emote/x/2x.webp",""" +
                    """"animated":false}],""" +
                    """"canManageEmotes":true,"canComposeDiscovery":true,"extra":1}""",
            )

            val catalog = api().catalog("9")

            assertEquals("catalog", lastPath)
            assertEquals("""{"guildId":"9"}""", transport.requests.last().text)
            assertTrue(catalog.canManageEmotes)
            val first = catalog.emotes.first()
            assertEquals("7TV|/7tv-cdn/emote/$ID/2x.webp", first.id)
            assertTrue(first.isAnimated && first.isOverlay && first.isAdded)
            assertEquals(listOf("7TV", "Static", "Regular"), catalog.emotes[1].filterTags)
            assertEquals(listOf("7TV", "Animated", "Overlaying", "Added", "lol"), first.filterTags)
        }

    @Test
    fun addsAndRemovesEmotes() =
        runTest {
            transport.respond(200, """{"message":"Added KEKW."}""")
            transport.respond(200, """{"message":"Removed KEKW."}""")
            val api = api()

            assertEquals("Added KEKW.", api.addEmote("9", ID))
            assertEquals("emotes", lastPath)
            assertEquals("""{"guildId":"9","emoteId":"$ID"}""", transport.requests.last().text)
            assertEquals("Removed KEKW.", api.removeEmote("9", ID))
            assertEquals("emotes/remove", lastPath)
        }

    @Test
    fun changesEmotesInBatches() =
        runTest {
            transport.respond(
                200,
                """[{"emoteId":"a","ok":true,"message":"Added a."},""" +
                    """{"emoteId":"b","ok":false,"message":"Taken."}]""",
            )

            val changes = api().changeEmotes("9", EmoteAction.Remove, listOf("a", "b"))

            assertEquals(
                listOf(EmoteChange("a", true, "Added a."), EmoteChange("b", false, "Taken.")),
                changes,
            )
            assertEquals("emotes/batch", lastPath)
            assertEquals(
                """{"guildId":"9","action":"remove","emoteIds":["a","b"]}""",
                transport.requests.last().text,
            )
        }

    @Test
    fun refusesEmptyOversizedAndDuplicatedBatches() =
        runTest {
            val api = api()
            for (ids in listOf(emptyList(), List(MAX_BATCH + 1) { "e$it" }, listOf("a", "a"))) {
                assertFailsWith<ApiError.Rejected> { api.changeEmotes("9", EmoteAction.Add, ids) }
            }
            assertTrue(transport.requests.isEmpty())
        }

    @Test
    fun readsHistoryPreviewsAndRestores() =
        runTest {
            transport.respond(
                200,
                """{"currentRevision":5,"revisions":[{"revision":5,"recordedAt":1700000000,""" +
                    """"actorId":"7","edit":{"type":"added","name":"KEKW"}},""" +
                    """{"revision":4,"recordedAt":1690000000,""" +
                    """"edit":{"type":"restored","revision":2}}]}""",
            )
            transport.respond(
                200,
                """{"currentRevision":5,"targetRevision":2,"added":["A"],"removed":[],""" +
                    """"updated":[],"orderChanged":false,""" +
                    """"currentSettings":{"allowEveryone":true,""" +
                    """"allowedRoles":[]},"restoredSettings":{"sevenTvSet":null,""" +
                    """"allowEveryone":true,"allowedRoles":[]}}""",
            )
            transport.respond(200, """{"currentRevision":6}""")
            val api = api()

            val history = api.catalogHistory("9")
            assertEquals("catalog/history", lastPath)
            assertEquals(5, history.currentRevision)
            assertEquals(CatalogEdit("restored", revision = 2), history.revisions[1].edit)
            assertEquals("7", history.revisions[0].actorId)
            assertEquals(listOf(5L, 4L), history.revisions.map(CatalogRevision::revision))
            assertEquals(1_700_000_000, history.revisions[0].recordedAt)

            val preview = api.previewCatalogRestore("9", 2)
            assertEquals("catalog/history/preview", lastPath)
            assertEquals(
                """{"guildId":"9","revision":2,"expectedRevision":null}""",
                transport.requests.last().text,
            )
            assertTrue(preview.hasChanges)

            assertEquals(6, api.restoreCatalog("9", preview))
            assertEquals("catalog/history/restore", lastPath)
            assertEquals(
                """{"guildId":"9","revision":2,"expectedRevision":5}""",
                transport.requests.last().text,
            )
        }

    @Test
    fun previewKnowsWhenNothingChanges() {
        val policy = EmotePolicy()
        val same = CatalogRestorePreview(5, 2, currentSettings = policy, restoredSettings = policy)
        assertFalse(same.hasChanges)
        assertTrue(same.copy(removed = listOf("A")).hasChanges)
        assertTrue(same.copy(updated = listOf("A")).hasChanges)
        assertTrue(same.copy(orderChanged = true).hasChanges)
        assertTrue(same.copy(restoredSettings = EmotePolicy(allowsEveryone = true)).hasChanges)
    }

    @Test
    fun resolvesDiscoveredEmotesAgainstTheCatalog() {
        val known =
            CatalogEmote(
                "Known",
                "7TV",
                "/a",
                isAnimated = false,
                isAdded = true,
                composeToken = "Known#2",
                sevenTvId = "k",
            )
        val shadow = known.copy(isAdded = false, composeToken = "other")
        val discovered =
            listOf(
                CatalogEmote("K", "7TV", "/k", isAnimated = false, sevenTvId = "k"),
                CatalogEmote("N", "7TV", "/n", isAnimated = false, sevenTvId = "n"),
                CatalogEmote("X", "7TV", "/x", isAnimated = false),
            )

        val open = Catalog(listOf(known, shadow), canComposeDiscovery = true).resolving(discovered)
        assertEquals(listOf(true, false, false), open.map { it.isAdded })
        assertEquals(listOf("Known#2", "7tv:n", null), open.map { it.composeToken })

        val closed = Catalog(emptyList()).resolving(discovered)
        assertEquals(listOf(null, null, null), closed.map { it.composeToken })
    }

    private companion object {
        const val ID = "01ARZ3NDEKTSV4RRFFQ69G5FAV"
    }
}
