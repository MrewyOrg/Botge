package io.github.mrewyorg.botge.app

import android.content.Intent
import androidx.compose.ui.test.assertIsDisplayed
import androidx.compose.ui.test.assertIsFocused
import androidx.compose.ui.test.assertIsNotFocused
import androidx.compose.ui.test.junit4.v2.createEmptyComposeRule
import androidx.compose.ui.test.onNodeWithTag
import androidx.compose.ui.test.onNodeWithText
import androidx.compose.ui.test.performClick
import androidx.core.content.pm.ShortcutManagerCompat
import androidx.test.core.app.ActivityScenario
import androidx.test.core.app.ApplicationProvider
import androidx.test.ext.junit.runners.AndroidJUnit4
import androidx.test.platform.app.InstrumentationRegistry
import io.github.mrewyorg.botge.testing.GUILDS_JSON
import io.github.mrewyorg.botge.testing.TestContainer
import io.github.mrewyorg.botge.testing.catalogJson
import io.github.mrewyorg.botge.testing.emote
import org.junit.After
import org.junit.Before
import org.junit.Rule
import org.junit.Test
import org.junit.runner.RunWith
import org.robolectric.annotation.Config
import kotlin.test.assertEquals
import kotlin.test.assertNull

/** The launcher shortcuts and the match notification open the right destination. */
@RunWith(AndroidJUnit4::class)
@Config(qualifiers = "w411dp-h914dp-xxhdpi")
class LaunchRequestsFlowTest {
    @get:Rule
    val compose = createEmptyComposeRule()

    private val application: BotgeApplication = ApplicationProvider.getApplicationContext()
    private val container = TestContainer(signedIn = true)
    private val scenarios = mutableListOf<ActivityScenario<MainActivity>>()

    @Before
    fun setUp() {
        container.transport.route("/guilds", 200, GUILDS_JSON)
        container.transport.route("/catalog", 200, catalogJson(listOf(emote(1, "KEKW"))))
        container.selection.select("1")
        application.containerOverride = container
    }

    @After
    fun reset() {
        scenarios.forEach(ActivityScenario<MainActivity>::close)
        scenarios.clear()
        application.containerOverride = null
    }

    private fun launch(request: LaunchRequest): ActivityScenario<MainActivity> {
        val intent = Intent(application, MainActivity::class.java).setAction(request.action)
        return ActivityScenario.launch<MainActivity>(intent).also(scenarios::add)
    }

    @Test
    fun publishesBothShortcuts() {
        launch(LaunchRequest.OpenGuess)

        val shortcuts =
            ShortcutManagerCompat
                .getDynamicShortcuts(application)
                .sortedBy { it.rank }
        assertEquals(listOf("SearchEmotes", "OpenGuess"), shortcuts.map { it.id })
        assertEquals(LaunchRequest.OpenGuess, LaunchRequest.from(shortcuts[1].intent.action))
        assertNull(LaunchRequest.from(Intent.ACTION_MAIN))
    }

    @Test
    fun opensGuess() {
        launch(LaunchRequest.OpenGuess)

        compose.onNodeWithTag("guess.create").assertIsDisplayed()
        assertNull(container.launchRequests.latest.value)
    }

    @Test
    fun focusesTheEmoteSearch() {
        launch(LaunchRequest.SearchEmotes)

        compose.onNodeWithTag("emotes.search").assertIsFocused()
        assertNull(container.launchRequests.latest.value)
    }

    @Test
    fun handlesARequestWhileRunning() {
        val scenario = ActivityScenario.launch(MainActivity::class.java).also(scenarios::add)
        compose.onNodeWithTag("emote.KEKW").assertIsDisplayed()

        scenario.onActivity { activity ->
            val intent =
                Intent(activity, MainActivity::class.java).setAction(LaunchRequest.OpenGuess.action)
            InstrumentationRegistry.getInstrumentation().callActivityOnNewIntent(activity, intent)
        }

        compose.onNodeWithTag("guess.create").assertIsDisplayed()
        assertNull(container.launchRequests.latest.value)
    }

    @Test
    fun dropsASearchThatNoServerCanShow() {
        container.selection.clear()
        launch(LaunchRequest.SearchEmotes)

        compose.onNodeWithTag("emotes.showServers").assertIsDisplayed()
        compose.waitUntil { container.launchRequests.latest.value == null }
        compose.onNodeWithTag("emotes.showServers").performClick()
        compose.onNodeWithText("Alpha Beta").performClick()

        compose.onNodeWithTag("emotes.search").assertIsNotFocused()
    }
}
