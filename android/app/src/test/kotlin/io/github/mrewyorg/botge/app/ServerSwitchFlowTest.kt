package io.github.mrewyorg.botge.app

import androidx.compose.ui.test.assertIsDisplayed
import androidx.compose.ui.test.assertIsNotEnabled
import androidx.compose.ui.test.hasTestTag
import androidx.compose.ui.test.junit4.v2.createEmptyComposeRule
import androidx.compose.ui.test.onNodeWithTag
import androidx.compose.ui.test.onNodeWithText
import androidx.compose.ui.test.performClick
import androidx.compose.ui.test.performScrollTo
import androidx.compose.ui.test.performTextReplacement
import androidx.test.core.app.ActivityScenario
import androidx.test.core.app.ApplicationProvider
import androidx.test.ext.junit.runners.AndroidJUnit4
import io.github.mrewyorg.botge.testing.GUILDS_JSON
import io.github.mrewyorg.botge.testing.TICKET_JSON
import io.github.mrewyorg.botge.testing.TestContainer
import io.github.mrewyorg.botge.testing.catalogJson
import io.github.mrewyorg.botge.testing.installFakeEmoteImages
import io.github.mrewyorg.botge.testing.resetFakeEmoteImages
import io.github.mrewyorg.botge.testing.routeSettings
import io.github.mrewyorg.botge.testing.stateMessage
import org.junit.After
import org.junit.Before
import org.junit.Rule
import org.junit.Test
import org.junit.runner.RunWith
import org.robolectric.annotation.Config
import kotlin.test.assertEquals
import kotlin.test.assertTrue

/** Switching servers asks before it ends a match or drops drafts, and then ends them. */
@RunWith(AndroidJUnit4::class)
@Config(qualifiers = "w411dp-h914dp-xxhdpi")
class ServerSwitchFlowTest {
    @get:Rule
    val compose = createEmptyComposeRule()

    private val application: BotgeApplication = ApplicationProvider.getApplicationContext()
    private val container = TestContainer(signedIn = true)
    private val scenarios = mutableListOf<ActivityScenario<MainActivity>>()

    @Before
    fun setUp() {
        installFakeEmoteImages(application)
        container.transport.route("/guilds", 200, GUILDS_JSON)
        container.transport.route("/catalog", 200, catalogJson(emptyList()))
        container.transport.route("/game/join", 200, TICKET_JSON)
        container.transport.routeSettings()
        container.selection.select("1")
        application.containerOverride = container
        ActivityScenario.launch(MainActivity::class.java).also(scenarios::add)
    }

    @After
    fun reset() {
        scenarios.forEach(ActivityScenario<MainActivity>::close)
        scenarios.clear()
        resetFakeEmoteImages()
        application.containerOverride = null
    }

    private fun pickServer(name: String) {
        compose.onNodeWithTag("nav.Servers").performClick()
        compose.onNodeWithText(name).performClick()
    }

    @Test
    fun asksBeforeDiscardingUnsavedSettings() {
        compose.onNodeWithTag("nav.Server").performClick()
        compose.waitUntil {
            compose.onAllNodes(hasTestTag("server.form")).fetchSemanticsNodes().isNotEmpty()
        }
        compose
            .onNodeWithTag("server.border.hex")
            .performScrollTo()
            .performTextReplacement("00ff00")

        pickServer("Zeta")
        compose
            .onNodeWithText("Your unsaved changes to Alpha Beta are discarded.")
            .assertIsDisplayed()
        compose.onNodeWithTag("servers.cancelSwitch").performClick()
        assertEquals("1", container.selection.selectedId.value)

        compose.onNodeWithText("Zeta").performClick()
        compose.onNodeWithTag("servers.confirmSwitch").performClick()
        assertEquals("3", container.selection.selectedId.value)

        // Coming back starts from the saved settings: the drafts ended with the old scope.
        pickServer("Alpha Beta")
        assertEquals("1", container.selection.selectedId.value)
        compose.onNodeWithTag("nav.Server").performClick()
        compose.waitUntil {
            compose.onAllNodes(hasTestTag("server.form")).fetchSemanticsNodes().isNotEmpty()
        }
        compose.onNodeWithTag("server.save").assertIsNotEnabled()
    }

    @Test
    fun switchingServersLeavesTheMatch() {
        compose.onNodeWithTag("nav.Guess").performClick()
        compose.onNodeWithTag("guess.create").performClick()
        compose.waitUntil { container.rooms.sockets.isNotEmpty() }
        val socket = container.rooms.latest
        socket.deliver(stateMessage("round", """"round":1,"remainingMs":20000,"hint":"K__W""""))
        compose.waitUntil { "1" in container.notifier.shown }

        pickServer("Zeta")
        compose.onNodeWithText("You leave the Guess match in Alpha Beta.").assertIsDisplayed()
        compose.onNodeWithTag("servers.confirmSwitch").performClick()

        compose.waitUntil { socket.isClosed }
        assertTrue(container.notifier.shown.isEmpty())
        compose.onNodeWithTag("nav.Guess").performClick()
        compose.onNodeWithTag("guess.create").assertIsDisplayed()
    }

    @Test
    fun switchesWithoutAskingWhenNothingIsLost() {
        pickServer("Zeta")

        assertEquals("3", container.selection.selectedId.value)
        assertTrue(
            compose.onAllNodes(hasTestTag("servers.switchDialog")).fetchSemanticsNodes().isEmpty(),
        )
    }
}
