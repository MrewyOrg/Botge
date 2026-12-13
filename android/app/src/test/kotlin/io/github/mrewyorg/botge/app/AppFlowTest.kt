package io.github.mrewyorg.botge.app

import android.app.Activity
import android.content.Intent
import androidx.browser.auth.AuthTabIntent
import androidx.compose.ui.test.assertIsDisplayed
import androidx.compose.ui.test.assertIsEnabled
import androidx.compose.ui.test.hasText
import androidx.compose.ui.test.junit4.v2.createEmptyComposeRule
import androidx.compose.ui.test.onNodeWithContentDescription
import androidx.compose.ui.test.onNodeWithTag
import androidx.compose.ui.test.onNodeWithText
import androidx.compose.ui.test.performClick
import androidx.compose.ui.test.performScrollTo
import androidx.core.net.toUri
import androidx.test.core.app.ActivityScenario
import androidx.test.core.app.ApplicationProvider
import androidx.test.ext.junit.runners.AndroidJUnit4
import androidx.test.platform.app.InstrumentationRegistry
import io.github.mrewyorg.botge.core.config.ConfigurationError
import io.github.mrewyorg.botge.testing.APPLICATION_ID
import io.github.mrewyorg.botge.testing.GUILDS_JSON
import io.github.mrewyorg.botge.testing.TOKENS_JSON
import io.github.mrewyorg.botge.testing.TestContainer
import org.junit.After
import org.junit.Rule
import org.junit.Test
import org.junit.runner.RunWith
import org.robolectric.Shadows.shadowOf
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

/** The whole app on Robolectric: configuration, Discord login, servers and logout. */
@RunWith(AndroidJUnit4::class)
class AppFlowTest {
    @get:Rule
    val compose = createEmptyComposeRule()

    private val application: BotgeApplication = ApplicationProvider.getApplicationContext()
    private val scenarios = mutableListOf<ActivityScenario<MainActivity>>()

    private fun launch(container: TestContainer): ActivityScenario<MainActivity> {
        application.containerOverride = container
        return ActivityScenario.launch(MainActivity::class.java).also(scenarios::add)
    }

    @After
    fun reset() {
        scenarios.forEach(ActivityScenario<MainActivity>::close)
        scenarios.clear()
        application.containerOverride = null
    }

    /** Taps Continue; returns the Auth Tab intent and the `state` its URL carries. */
    private fun startLogin(scenario: ActivityScenario<MainActivity>): Pair<Intent, String> {
        compose.onNodeWithTag("login.discord").performClick()
        var started: Intent? = null
        scenario.onActivity { started = shadowOf(it).nextStartedActivityForResult?.intent }
        val url = assertNotNull(started?.data, "Continue opens the login page")
        assertEquals("discord.com", url.host)
        assertEquals(
            "discord-$APPLICATION_ID",
            started?.getStringExtra(AuthTabIntent.EXTRA_REDIRECT_SCHEME),
        )
        return started!! to assertNotNull(url.getQueryParameter("state"))
    }

    private fun deliver(
        activity: MainActivity,
        intent: Intent,
    ) {
        InstrumentationRegistry.getInstrumentation().callActivityOnNewIntent(activity, intent)
    }

    private fun redirect(state: String): Intent {
        val uri = "discord-$APPLICATION_ID:/authorize/callback?code=abc&state=$state"
        return Intent(Intent.ACTION_VIEW, uri.toUri())
    }

    @Test
    fun unconfiguredBuildExplainsTheMissingValue() {
        launch(TestContainer(unconfigured = ConfigurationError.MissingApiBaseUrl))

        compose.onNodeWithTag("config.error").assertIsDisplayed()
        compose.onNodeWithText("botge.apiBaseUrl", substring = true).assertIsDisplayed()
    }

    @Test
    fun logsInThroughTheAuthTabAndListsServers() {
        val container = TestContainer()
        container.transport.respond(200, TOKENS_JSON)
        container.transport.respond(200, GUILDS_JSON)
        val scenario = launch(container)
        compose.onNodeWithText("Continue with Discord").assertIsDisplayed()

        val (authTab, state) = startLogin(scenario)
        scenario.onActivity { activity ->
            shadowOf(activity).receiveResult(authTab, Activity.RESULT_OK, redirect(state))
        }

        compose.waitUntil { container.session.isSignedIn.value }
        compose.onNodeWithText("Alpha Beta").assertIsDisplayed()
        compose.onNodeWithText("Administrator").assertIsDisplayed()
        assertTrue(
            "code=abc" in
                container.transport.requests
                    .first()
                    .body!!
                    .decodeToString(),
        )
    }

    @Test
    fun acceptsTheRedirectThroughTheIntentFilter() {
        val container = TestContainer()
        container.transport.respond(200, TOKENS_JSON)
        container.transport.respond(200, GUILDS_JSON)
        val scenario = launch(container)

        val (_, state) = startLogin(scenario)
        scenario.onActivity { deliver(it, redirect(state)) }

        compose.waitUntil { container.session.isSignedIn.value }
        compose.onNodeWithText("Gamma Delta Epsilon").assertIsDisplayed()
    }

    @Test
    fun cancelledLoginIsSilentAndCanRestart() {
        val scenario = launch(TestContainer())
        val (authTab, _) = startLogin(scenario)

        scenario.onActivity { activity ->
            shadowOf(activity).receiveResult(authTab, Activity.RESULT_CANCELED, null)
        }

        compose.onNodeWithText("Login was cancelled.").assertDoesNotExist()
        compose.onNodeWithTag("login.discord").assertIsEnabled()
    }

    @Test
    fun forgedRedirectIsIgnored() {
        val container = TestContainer()
        container.transport.respond(200, TOKENS_JSON)
        container.transport.respond(200, GUILDS_JSON)
        val scenario = launch(container)
        val (_, state) = startLogin(scenario)

        scenario.onActivity { deliver(it, redirect("forged")) }

        compose
            .onNodeWithText("Discord’s answer could not be verified. Try logging in again.")
            .assertDoesNotExist()
        assertTrue(container.transport.requests.isEmpty())
        scenario.onActivity { deliver(it, redirect(state)) }
        compose.waitUntil { container.session.isSignedIn.value }
    }

    @Test
    fun ignoresUnrelatedIntents() {
        val container = TestContainer()
        val scenario = launch(container)

        scenario.onActivity {
            deliver(it, Intent(Intent.ACTION_VIEW, FOREIGN_LINK.toUri()))
            deliver(it, Intent(Intent.ACTION_MAIN))
        }

        assertEquals(null, container.loginCallbacks.latest.value)
    }

    @Test
    fun saysWhenAdvancedProtectionIsOn() {
        val container = TestContainer(advancedProtectionOn = false)
        launch(container)
        compose.onNodeWithTag("login.advancedProtection").assertDoesNotExist()

        container.protection.isEnabled.value = true

        compose.onNodeWithTag("login.advancedProtection").performScrollTo().assertIsDisplayed()
    }

    @Test
    fun selectsServersAndLogsOut() {
        val container = TestContainer(signedIn = true)
        container.transport.route("/guilds", 200, GUILDS_JSON)
        container.transport.route("/catalog", 200, """{"emotes":[]}""")
        container.transport.respond(200, "")
        launch(container)

        compose.onNodeWithText("Zeta").performClick()
        compose.onNodeWithText("No emotes").assertIsDisplayed()
        compose.onNodeWithTag("nav.Servers").performClick()
        compose.onNodeWithContentDescription("Selected").assertIsDisplayed()
        assertEquals("3", container.selection.selectedId.value)

        compose.onNodeWithTag("servers.menu").performClick()
        compose.onNodeWithTag("servers.signOut").performClick()
        compose.onNodeWithText("Log out of Botge?").assertIsDisplayed()
        compose.onNodeWithTag("servers.confirmSignOut").performClick()

        compose.waitUntil { !container.session.isSignedIn.value }
        compose.onNodeWithText("Continue with Discord").assertIsDisplayed()
        assertEquals(null, container.selection.selectedId.value)
    }

    @Test
    fun aLoginThatCannotBeRemovedStaysSignedInAndSaysSo() {
        val container = TestContainer(signedIn = true)
        container.transport.route("/guilds", 200, GUILDS_JSON)
        container.transport.route("/catalog", 200, """{"emotes":[]}""")
        container.store.failsDeletes = true
        launch(container)
        compose.onNodeWithText("Zeta").performClick()
        compose.onNodeWithTag("nav.Servers").performClick()

        compose.onNodeWithTag("servers.menu").performClick()
        compose.onNodeWithTag("servers.signOut").performClick()
        compose.onNodeWithTag("servers.confirmSignOut").performClick()

        val failure = hasText("Couldn’t log out")
        compose.waitUntil { compose.onAllNodes(failure).fetchSemanticsNodes().isNotEmpty() }
        assertTrue(container.session.isSignedIn.value)
        assertEquals("3", container.selection.selectedId.value)
        compose.onNodeWithTag("servers.signOutFailed").performClick()
        compose.waitUntil { compose.onAllNodes(failure).fetchSemanticsNodes().isEmpty() }
        compose.onNodeWithContentDescription("Selected").assertIsDisplayed()
    }

    @Test
    fun logoutEndsTheAccountAndTheNextLoginLoadsItsOwnServers() {
        val container = TestContainer(signedIn = true)
        container.transport.route("/guilds", 200, GUILDS_JSON)
        container.transport.route("/guilds", 200, """{"guilds":[{"id":"7","name":"Omega"}]}""")
        container.transport.route("/catalog", 200, """{"emotes":[]}""")
        container.transport.route("/oauth2/token", 200, TOKENS_JSON)
        container.transport.route("/revoke", 200, "")
        val scenario = launch(container)
        compose.onNodeWithText("Zeta").performClick()
        compose.onNodeWithTag("nav.Servers").performClick()

        compose.onNodeWithTag("servers.menu").performClick()
        compose.onNodeWithTag("servers.signOut").performClick()
        compose.onNodeWithTag("servers.confirmSignOut").performClick()
        compose.waitUntil { !container.session.isSignedIn.value }
        compose.waitUntil { container.cacheClears == 1 }

        val (authTab, state) = startLogin(scenario)
        scenario.onActivity { activity ->
            shadowOf(activity).receiveResult(authTab, Activity.RESULT_OK, redirect(state))
        }
        compose.waitUntil { container.session.isSignedIn.value }
        compose.onNodeWithText("Omega").assertIsDisplayed()
        assertTrue(compose.onAllNodes(hasText("Zeta")).fetchSemanticsNodes().isEmpty())
        assertEquals(2, container.transport.sent("/guilds").size)
    }

    @Test
    fun showsFailuresWithRetryAndEmptyLists() {
        val container = TestContainer(signedIn = true)
        container.transport.fail()
        container.transport.respond(200, """{"guilds":[]}""")
        launch(container)

        compose.onNodeWithText("Servers unavailable").assertIsDisplayed()
        compose
            .onNodeWithText("Botge could not be reached. Check your connection and try again.")
            .assertIsDisplayed()
        compose.onNodeWithTag("servers.retry").performClick()

        compose.onNodeWithText("No shared servers").assertIsDisplayed()
    }

    @Test
    fun expiredLoginReturnsToTheLoginScreen() {
        val container = TestContainer(signedIn = true)
        container.transport.respond(401, """{"message":"Unknown token"}""")
        container.transport.respond(200, "")
        launch(container)

        compose.waitUntil { !container.session.isSignedIn.value }
        compose.onNodeWithText("Continue with Discord").assertIsDisplayed()
    }

    private companion object {
        /** A link that is not Discord's redirect. */
        const val FOREIGN_LINK = "https://example.com"
    }
}
