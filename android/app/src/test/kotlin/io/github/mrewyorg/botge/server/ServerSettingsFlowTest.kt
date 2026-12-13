package io.github.mrewyorg.botge.server

import androidx.compose.ui.semantics.SemanticsProperties
import androidx.compose.ui.test.SemanticsMatcher
import androidx.compose.ui.test.assert
import androidx.compose.ui.test.assertContentDescriptionEquals
import androidx.compose.ui.test.assertHeightIsAtLeast
import androidx.compose.ui.test.assertIsDisplayed
import androidx.compose.ui.test.assertIsEnabled
import androidx.compose.ui.test.assertIsNotEnabled
import androidx.compose.ui.test.assertIsSelected
import androidx.compose.ui.test.assertWidthIsAtLeast
import androidx.compose.ui.test.hasTestTag
import androidx.compose.ui.test.hasText
import androidx.compose.ui.test.isHeading
import androidx.compose.ui.test.junit4.v2.createEmptyComposeRule
import androidx.compose.ui.test.onNodeWithTag
import androidx.compose.ui.test.onNodeWithText
import androidx.compose.ui.test.performClick
import androidx.compose.ui.test.performScrollTo
import androidx.compose.ui.test.performTextReplacement
import androidx.compose.ui.unit.dp
import androidx.test.core.app.ActivityScenario
import androidx.test.core.app.ApplicationProvider
import androidx.test.ext.junit.runners.AndroidJUnit4
import io.github.mrewyorg.botge.app.BotgeApplication
import io.github.mrewyorg.botge.app.MainActivity
import io.github.mrewyorg.botge.testing.GUILDS_JSON
import io.github.mrewyorg.botge.testing.TestContainer
import io.github.mrewyorg.botge.testing.VOICE_JSON
import io.github.mrewyorg.botge.testing.catalogJson
import io.github.mrewyorg.botge.testing.routeSettings
import org.junit.After
import org.junit.Before
import org.junit.Rule
import org.junit.Test
import org.junit.runner.RunWith
import org.robolectric.annotation.Config
import kotlin.test.assertEquals
import kotlin.test.assertTrue

/** The server settings on Robolectric: editing, saving, discarding and the member view. */
@RunWith(AndroidJUnit4::class)
@Config(qualifiers = "w411dp-h914dp-xxhdpi")
class ServerSettingsFlowTest {
    @get:Rule
    val compose = createEmptyComposeRule()

    private val application: BotgeApplication = ApplicationProvider.getApplicationContext()
    private val container = TestContainer(signedIn = true)
    private val scenarios = mutableListOf<ActivityScenario<MainActivity>>()

    @Before
    fun setUp() {
        container.transport.route("/guilds", 200, GUILDS_JSON)
        container.transport.route("/catalog", 200, catalogJson(emptyList()))
    }

    @After
    fun reset() {
        scenarios.forEach(ActivityScenario<MainActivity>::close)
        scenarios.clear()
        application.containerOverride = null
    }

    private fun launch(selectedId: String = "1"): ActivityScenario<MainActivity> {
        container.selection.select(selectedId)
        application.containerOverride = container
        val scenario = ActivityScenario.launch(MainActivity::class.java).also(scenarios::add)
        compose.onNodeWithTag("nav.Server").performClick()
        return scenario
    }

    private fun waitForForm() {
        compose.waitUntil {
            compose.onAllNodes(hasTestTag("server.form")).fetchSemanticsNodes().isNotEmpty()
        }
    }

    @Test
    fun administratorEditsAndSaves() {
        container.transport.routeSettings()
        container.transport.route(
            "/settings/voice",
            200,
            VOICE_JSON.replace(""""channelId":"c1"""", """"channelId":"c2""""),
        )
        container.transport.route("/settings/border", 200, """{"color":"00FF00"}""")
        launch()
        waitForForm()

        compose.onNodeWithText("Lounge").assertIsDisplayed()
        compose.onNodeWithTag("server.save").assertIsNotEnabled()
        compose.onNodeWithTag("server.voice.channel").performClick()
        compose.onNodeWithTag("server.channel.c2").performClick()
        compose.onNodeWithText("Stage").assertIsDisplayed()
        compose
            .onNodeWithTag("server.border.hex")
            .performScrollTo()
            .performTextReplacement("00ff00")
        compose.onNodeWithTag("server.save").assertIsEnabled().performClick()

        compose.onNodeWithText("Settings saved.").assertIsDisplayed()
        compose.waitUntil(SNACKBAR_TIMEOUT) {
            compose.onAllNodes(hasText("Settings saved.")).fetchSemanticsNodes().isEmpty()
        }
        val voice =
            container.transport
                .sent("/settings/voice")
                .single()
                .body!!
                .decodeToString()
        assertTrue("\"c2\"" in voice, voice)
        val border =
            container.transport
                .sent("/settings/border")
                .single()
                .body!!
                .decodeToString()
        assertTrue("00FF00" in border, border)
        assertTrue(container.transport.sent("/settings/emotes").isEmpty())
    }

    @Test
    fun picksManagerRolesAndDiscardsAfterConfirming() {
        container.transport.routeSettings()
        launch()
        waitForForm()

        compose.onNodeWithTag("server.managers.roles").performScrollTo().performClick()
        compose.onNodeWithTag("role.r2").performClick()
        compose.onNodeWithTag("roles.done").performClick()
        compose.onNodeWithTag("server.voice.statusEnabled").performScrollTo().performClick()
        compose.onNodeWithTag("server.voice.status").assertIsNotEnabled()

        compose.onNodeWithTag("server.discard").performClick()
        compose.onNodeWithText("Discard your changes?").assertIsDisplayed()
        compose.onNodeWithTag("server.confirmDiscard").performClick()

        compose.onNodeWithTag("server.voice.status").assertIsEnabled()
        compose.onNodeWithTag("server.save").assertIsNotEnabled()
        compose.waitUntil {
            compose.onAllNodes(hasTestTag("server.discard")).fetchSemanticsNodes().isEmpty()
        }
    }

    @Test
    fun rejectsATooLongStatus() {
        container.transport.routeSettings()
        launch()
        waitForForm()

        compose.onNodeWithText("Voice").assert(isHeading())
        compose.onNodeWithTag("server.voice.status").performTextReplacement("x".repeat(129))

        val error = "The status can’t be longer than 128 bytes."
        // The error belongs to the field, so it is read with it, and it is announced.
        compose.onNodeWithTag("server.voice.status").assert(hasText(error))
        compose
            .onNodeWithText(error, useUnmergedTree = true)
            .assert(SemanticsMatcher.keyIsDefined(SemanticsProperties.LiveRegion))
        compose.onNodeWithText("Botge applies voice changes shortly after you save.").assertExists()
        compose.onNodeWithTag("server.save").assertIsNotEnabled()
    }

    @Test
    fun rejectsAMalformedSevenTvSet() {
        container.transport.routeSettings()
        launch()
        waitForForm()

        compose
            .onNodeWithTag("server.sources.sevenTv")
            .performScrollTo()
            .performTextReplacement("abc")

        compose
            .onNodeWithTag("server.sources.sevenTv")
            .assert(hasText("A 7TV set ID has 24 or 26 letters and digits."))
        compose.onNodeWithText("Emote sources").assert(isHeading())
        compose.onNodeWithTag("server.save").assertIsNotEnabled()
    }

    @Test
    fun membersOnlyChangeTheirBorder() {
        container.transport.routeSettings(border = "")
        launch(selectedId = "2")
        waitForForm()

        compose.onNodeWithTag("server.memberNote").assertIsDisplayed()
        assertTrue(
            compose.onAllNodes(hasTestTag("server.voice.channel")).fetchSemanticsNodes().isEmpty(),
        )
        compose.onNodeWithTag("server.border.enabled").performClick()
        compose
            .onNodeWithTag("server.border.swatch.FFFFFF")
            .assertIsDisplayed()
            .assertWidthIsAtLeast(MIN_TOUCH)
            .assertHeightIsAtLeast(MIN_TOUCH)
            .assertContentDescriptionEquals("White")
        compose.onNodeWithTag("server.border.swatch.F44336").performClick().assertIsSelected()
        compose.onNodeWithTag("server.border.hex").assert(hasText("F44336"))
        compose.onNodeWithTag("server.save").assertIsEnabled()
    }

    @Test
    fun retriesAfterAFailedLoad() {
        container.transport.routeFailure("/settings/border/read")
        container.transport.routeSettings()
        launch()

        compose.onNodeWithText("Settings unavailable").assertIsDisplayed()
        compose.onNodeWithTag("server.retry").performClick()

        waitForForm()
        assertEquals(2, container.transport.sent("/settings/border/read").size)
    }

    private companion object {
        val MIN_TOUCH = 48.dp

        const val SNACKBAR_TIMEOUT = 20_000L
    }
}
