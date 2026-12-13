package io.github.mrewyorg.botge.about

import androidx.compose.ui.test.assertIsDisplayed
import androidx.compose.ui.test.hasTestTag
import androidx.compose.ui.test.junit4.v2.createEmptyComposeRule
import androidx.compose.ui.test.onNodeWithTag
import androidx.compose.ui.test.onNodeWithText
import androidx.compose.ui.test.performClick
import androidx.test.core.app.ActivityScenario
import androidx.test.core.app.ApplicationProvider
import androidx.test.espresso.Espresso
import androidx.test.ext.junit.runners.AndroidJUnit4
import io.github.mrewyorg.botge.BuildConfig
import io.github.mrewyorg.botge.app.BotgeApplication
import io.github.mrewyorg.botge.app.MainActivity
import io.github.mrewyorg.botge.testing.GUILDS_JSON
import io.github.mrewyorg.botge.testing.TestContainer
import org.junit.After
import org.junit.Rule
import org.junit.Test
import org.junit.runner.RunWith
import org.robolectric.annotation.Config

/** About & legal on Robolectric: the version and each bundled document. */
@RunWith(AndroidJUnit4::class)
@Config(qualifiers = "w411dp-h914dp-xxhdpi")
class AboutFlowTest {
    @get:Rule
    val compose = createEmptyComposeRule()

    private val application: BotgeApplication = ApplicationProvider.getApplicationContext()
    private val container = TestContainer(signedIn = true)
    private val scenarios = mutableListOf<ActivityScenario<MainActivity>>()

    @After
    fun reset() {
        scenarios.forEach(ActivityScenario<MainActivity>::close)
        scenarios.clear()
        application.containerOverride = null
    }

    private fun openDocument(document: LegalDocument) {
        compose.onNodeWithTag("about.$document").performClick()
        compose.waitUntil {
            compose.onAllNodes(hasTestTag("legal.document")).fetchSemanticsNodes().isNotEmpty()
        }
    }

    @Test
    fun showsTheVersionAndEachDocument() {
        container.transport.route("/guilds", 200, GUILDS_JSON)
        application.containerOverride = container
        ActivityScenario.launch(MainActivity::class.java).also(scenarios::add)

        compose.onNodeWithTag("servers.menu").performClick()
        compose.onNodeWithTag("servers.about").performClick()
        val version = "${BuildConfig.VERSION_NAME} (${BuildConfig.VERSION_CODE})"
        compose.onNodeWithText(version).assertIsDisplayed()

        openDocument(LegalDocument.Terms)
        compose.onNodeWithText("Who provides the app").assertIsDisplayed()
        compose.onNodeWithTag("about.back").performClick()
        openDocument(LegalDocument.Privacy)
        compose.onNodeWithText("No tracking").assertIsDisplayed()
        Espresso.pressBack()
        openDocument(LegalDocument.License)
        compose.onNodeWithText("MIT License", substring = true).assertIsDisplayed()
        Espresso.pressBack()
        compose.onNodeWithTag("about.back").performClick()

        compose.onNodeWithTag("servers.menu").assertIsDisplayed()
    }
}
