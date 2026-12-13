package io.github.mrewyorg.botge.emotes

import android.content.ClipboardManager
import androidx.compose.ui.semantics.SemanticsActions
import androidx.compose.ui.semantics.SemanticsProperties
import androidx.compose.ui.test.assert
import androidx.compose.ui.test.assertHeightIsAtLeast
import androidx.compose.ui.test.assertIsDisplayed
import androidx.compose.ui.test.assertIsOff
import androidx.compose.ui.test.assertIsOn
import androidx.compose.ui.test.hasTestTag
import androidx.compose.ui.test.hasText
import androidx.compose.ui.test.isHeading
import androidx.compose.ui.test.junit4.v2.createEmptyComposeRule
import androidx.compose.ui.test.longClick
import androidx.compose.ui.test.onNodeWithContentDescription
import androidx.compose.ui.test.onNodeWithTag
import androidx.compose.ui.test.onNodeWithText
import androidx.compose.ui.test.performClick
import androidx.compose.ui.test.performScrollToIndex
import androidx.compose.ui.test.performTextInput
import androidx.compose.ui.test.performTouchInput
import androidx.compose.ui.unit.dp
import androidx.test.core.app.ActivityScenario
import androidx.test.core.app.ApplicationProvider
import androidx.test.espresso.Espresso
import androidx.test.ext.junit.runners.AndroidJUnit4
import io.github.mrewyorg.botge.app.BotgeApplication
import io.github.mrewyorg.botge.app.MainActivity
import io.github.mrewyorg.botge.testing.GUILDS_JSON
import io.github.mrewyorg.botge.testing.TestContainer
import io.github.mrewyorg.botge.testing.catalogJson
import io.github.mrewyorg.botge.testing.discoveryJson
import io.github.mrewyorg.botge.testing.emote
import io.github.mrewyorg.botge.testing.installFakeEmoteImages
import io.github.mrewyorg.botge.testing.pageBody
import io.github.mrewyorg.botge.testing.requestedPages
import io.github.mrewyorg.botge.testing.resetFakeEmoteImages
import org.junit.After
import org.junit.Before
import org.junit.Rule
import org.junit.Test
import org.junit.runner.RunWith
import org.robolectric.annotation.Config
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

/** The emotes screens on Robolectric: catalog, rankings, preview, changes and history. */
@RunWith(AndroidJUnit4::class)
@Config(qualifiers = "w411dp-h914dp-xxhdpi")
class EmotesFlowTest {
    @get:Rule
    val compose = createEmptyComposeRule()

    private val application: BotgeApplication = ApplicationProvider.getApplicationContext()
    private val container = TestContainer(signedIn = true)
    private val scenarios = mutableListOf<ActivityScenario<MainActivity>>()
    private val catalog =
        listOf(
            emote(1, "KEKW", isAdded = true, tags = listOf("laugh")),
            emote(2, "PepeDance", isAdded = true),
            emote(3, "Clap"),
        )

    @Before
    fun setUp() {
        installFakeEmoteImages(application)
        container.transport.route("/guilds", 200, GUILDS_JSON)
        container.transport.route("/catalog", 200, catalogJson(catalog))
    }

    @After
    fun reset() {
        scenarios.forEach(ActivityScenario<MainActivity>::close)
        scenarios.clear()
        resetFakeEmoteImages()
        application.containerOverride = null
    }

    private fun launch(selectedId: String? = "1"): ActivityScenario<MainActivity> {
        selectedId?.let(container.selection::select)
        application.containerOverride = container
        return ActivityScenario.launch(MainActivity::class.java).also(scenarios::add)
    }

    private fun routeRanking(pages: Int) {
        for (page in 1..pages) {
            val first = 100 + (page - 1) * PAGE_SIZE
            container.sevenTv.route(
                "gql",
                200,
                discoveryJson(first until first + PAGE_SIZE, pages),
                pageBody(page),
            )
        }
    }

    @Test
    fun choosesAServerFirst() {
        launch(selectedId = null)

        compose.onNodeWithText("Alpha Beta").performClick()

        compose.onNodeWithTag("emote.KEKW").assertIsDisplayed()
        assertEquals("1", container.selection.selectedId.value)
        compose.onNodeWithTag("nav.Emotes").assertIsDisplayed()
    }

    @Test
    fun asksForAServerBeforeShowingEmotes() {
        launch(selectedId = null)

        compose.onNodeWithTag("nav.Emotes").performClick()
        compose.onNodeWithText("Choose a server").assertIsDisplayed()
        compose.onNodeWithTag("emotes.showServers").performClick()

        compose.onNodeWithText("Alpha Beta").assertIsDisplayed()
    }

    @Test
    fun longPressStartsSelectingWithThatEmote() {
        launch()

        compose.onNodeWithTag("emote.PepeDance").performTouchInput { longClick() }

        compose.onNodeWithText("1 selected").assertIsDisplayed()
        compose.onNodeWithTag("emotes.cancelSelection").performClick()
        compose.onNodeWithTag("emotes.menu").assertIsDisplayed()
    }

    @Test
    fun systemBackLeavesSelectionMode() {
        launch()

        compose.onNodeWithTag("emote.PepeDance").performTouchInput { longClick() }
        compose.onNodeWithText("1 selected").assertIsDisplayed()
        Espresso.pressBack()

        compose.onNodeWithTag("emotes.menu").assertIsDisplayed()
        compose.onNodeWithText("1 selected").assertDoesNotExist()
    }

    @Test
    fun tilesReadTheirNameOnceWithTheirActions() {
        launch()

        val tile = compose.onNodeWithTag("emote.KEKW").fetchSemanticsNode().config
        assertEquals(listOf("KEKW", "Added"), tile[SemanticsProperties.Text].map { it.text })
        assertFalse(SemanticsProperties.ContentDescription in tile)
        assertEquals("Preview", tile[SemanticsActions.OnClick].label)
        assertEquals("Select emotes", tile[SemanticsActions.OnLongClick].label)

        compose.onNodeWithTag("emote.KEKW").performTouchInput { longClick() }
        val picked = compose.onNodeWithTag("emote.KEKW").fetchSemanticsNode().config
        assertEquals(listOf("KEKW"), picked[SemanticsProperties.Text].map { it.text })
        assertTrue(picked[SemanticsProperties.Selected])
        assertFalse(SemanticsProperties.ContentDescription in picked)
        assertEquals("Deselect", picked[SemanticsActions.OnClick].label)
        val other = compose.onNodeWithTag("emote.PepeDance").fetchSemanticsNode().config
        assertEquals("Select", other[SemanticsActions.OnClick].label)
    }

    @Test
    fun opensAndClosesTheEmotePreview() {
        launch()

        compose.onNodeWithTag("emote.KEKW").performClick()

        compose.onNodeWithTag("preview.sheet").assertIsDisplayed()
        compose.onNodeWithTag("preview.image").assertIsDisplayed()
        compose.onNodeWithText("laugh").assertIsDisplayed()
        compose.onNodeWithTag("preview.remove").assertIsDisplayed()
        compose.onNodeWithTag("preview.copy").performClick()
        compose.waitUntil {
            val clipboard = application.getSystemService(ClipboardManager::class.java)
            clipboard.primaryClip?.getItemAt(0)?.text == "KEKW"
        }
        Espresso.pressBack()
        compose.waitUntil {
            compose.onAllNodes(hasTestTag("preview.sheet")).fetchSemanticsNodes().isEmpty()
        }
    }

    @Test
    fun removesAnEmoteAfterConfirming() {
        container.transport.route("/emotes/remove", 200, """{"message":"Removed KEKW."}""")
        launch()

        compose.onNodeWithTag("emote.KEKW").performClick()
        compose.onNodeWithTag("preview.remove").performClick()
        compose.onNodeWithText("Remove KEKW from the server?").assertIsDisplayed()
        compose.onNodeWithTag("preview.confirmRemove").performClick()

        compose.onNodeWithText("Removed KEKW.").assertIsDisplayed()
        assertEquals(1, container.transport.sent("/emotes/remove").size)
    }

    @Test
    fun rankingsLoadEveryPageAsTheGridScrolls() {
        routeRanking(pages = 3)
        launch()

        compose.onNodeWithTag("emotes.source.Trending").performClick()
        compose.onNodeWithTag("emote.Seven100").assertIsDisplayed()
        var total = PAGE_SIZE
        repeat(3) {
            compose.onNodeWithTag("emotes.grid").performScrollToIndex(total)
            compose.waitForIdle()
            total = minOf(total + PAGE_SIZE, PAGE_SIZE * 3)
        }

        assertEquals(listOf(1, 2, 3), container.sevenTv.requestedPages())
        compose.onNodeWithText("You’ve reached the end.").assertIsDisplayed()
    }

    @Test
    fun addsARankingEmoteFromThePreview() {
        routeRanking(pages = 1)
        container.transport.route("/emotes", 200, """{"message":"Added Seven100."}""")
        launch()

        compose.onNodeWithTag("emotes.source.Top").performClick()
        compose.onNodeWithTag("emote.Seven100").performClick()
        compose.onNodeWithTag("preview.add").performClick()

        compose.onNodeWithText("Added Seven100.").assertIsDisplayed()
        assertTrue(
            "TOP_ALL_TIME" in
                container.sevenTv.requests
                    .single()
                    .body!!
                    .decodeToString(),
        )
    }

    @Test
    fun removesSelectedEmotesInABatch() {
        container.transport.route(
            "/emotes/batch",
            200,
            """[{"emoteId":"${catalog[0].sevenTvId}","ok":true,"message":"Removed."}]""",
        )
        launch()

        compose.onNodeWithTag("emotes.menu").performClick()
        compose.onNodeWithTag("emotes.select").performClick()
        compose.onNodeWithTag("emote.KEKW").performClick()
        compose.onNodeWithText("1 selected").assertIsDisplayed()
        compose.onNodeWithTag("emotes.applySelection").performClick()
        compose.onNodeWithText("Remove 1 emote from the server?").assertIsDisplayed()
        compose.onNodeWithTag("emotes.confirmRemoval").performClick()

        compose.onNodeWithText("Removed 1 emote.").assertIsDisplayed()
        compose.onNodeWithTag("emotes.menu").assertIsDisplayed()
    }

    @Test
    fun searchesAndFiltersTheCatalog() {
        launch()

        compose.onNodeWithTag("emotes.search").performTextInput("pe")
        compose.onNodeWithTag("emote.KEKW").assertDoesNotExist()
        compose.onNodeWithTag("emote.PepeDance").assertIsDisplayed()

        compose.onNodeWithTag("emotes.filters").performClick()
        compose.onNodeWithTag("filters.motion.Static").performClick()
        Espresso.pressBack()
        compose.onNodeWithText("No emotes match your search and filters.").assertIsDisplayed()
        compose.onNodeWithContentDescription("Filters, 1 active").assertIsDisplayed()
    }

    @Test
    fun filterSheetHasHeadingsAndALabelledSwitch() {
        launch()

        compose.onNodeWithTag("emotes.filters").performClick()
        compose.onNodeWithText("Motion").assert(isHeading())
        compose.onNodeWithText("Overlay").assert(isHeading())
        compose
            .onNodeWithTag("filters.added")
            .assert(hasText("Only emotes the server added"))
            .assertHeightIsAtLeast(48.dp)
            .assertIsOff()
            .performClick()
            .assertIsOn()
        Espresso.pressBack()

        compose.onNodeWithTag("emote.Clap").assertDoesNotExist()
        compose.onNodeWithContentDescription("Filters, 1 active").assertIsDisplayed()
    }

    @Test
    fun restoresARevisionFromTheHistory() {
        container.transport.route("/catalog/history", 200, HISTORY)
        container.transport.route("/catalog/history/preview", 200, PREVIEW)
        container.transport.route("/catalog/history/restore", 200, """{"currentRevision":6}""")
        launch()

        compose.onNodeWithTag("emotes.menu").performClick()
        compose.onNodeWithTag("emotes.history").performClick()
        compose.onNodeWithText("Current revision #5").assert(isHeading())
        compose.onNodeWithTag("history.revision.4").performClick()
        compose.onNodeWithText("Restore revision #4").assert(isHeading())
        compose.onNodeWithTag("history.restore").performClick()
        compose.onNodeWithTag("history.confirm").performClick()

        compose.onNodeWithText("Restore saved as revision #6.").assertIsDisplayed()
        compose.waitUntil { container.transport.sent("/catalog").size == 2 }
        compose.onNodeWithTag("history.back").performClick()
        compose.onNodeWithTag("emote.KEKW").assertIsDisplayed()
    }

    private companion object {
        const val PAGE_SIZE = 24
        const val HISTORY =
            """{"currentRevision":5,"revisions":[{"revision":5,"recordedAt":1700000000,""" +
                """"actorId":"42","edit":{"type":"added","name":"KEKW"}},""" +
                """{"revision":4,"recordedAt":1690000000,"edit":{"type":"settings"}}]}"""
        const val PREVIEW =
            """{"currentRevision":5,"targetRevision":4,"added":[],"removed":["KEKW"],""" +
                """"updated":[],"orderChanged":true,"currentSettings":{"allowEveryone":false,""" +
                """"allowedRoles":[]},"restoredSettings":{"allowEveryone":true,"allowedRoles":["7"]}}"""
    }
}
