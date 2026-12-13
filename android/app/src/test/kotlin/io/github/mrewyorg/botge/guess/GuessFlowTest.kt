package io.github.mrewyorg.botge.guess

import androidx.compose.ui.test.assertIsDisplayed
import androidx.compose.ui.test.assertIsEnabled
import androidx.compose.ui.test.assertIsFocused
import androidx.compose.ui.test.assertIsNotEnabled
import androidx.compose.ui.test.assertIsNotFocused
import androidx.compose.ui.test.assertTextEquals
import androidx.compose.ui.test.junit4.v2.createEmptyComposeRule
import androidx.compose.ui.test.onNodeWithTag
import androidx.compose.ui.test.onNodeWithText
import androidx.compose.ui.test.performClick
import androidx.compose.ui.test.performTextInput
import androidx.test.core.app.ActivityScenario
import androidx.test.core.app.ApplicationProvider
import androidx.test.espresso.Espresso
import androidx.test.ext.junit.runners.AndroidJUnit4
import io.github.mrewyorg.botge.app.BotgeApplication
import io.github.mrewyorg.botge.app.MainActivity
import io.github.mrewyorg.botge.testing.FakeRoomSocket
import io.github.mrewyorg.botge.testing.GUILDS_JSON
import io.github.mrewyorg.botge.testing.TICKET_JSON
import io.github.mrewyorg.botge.testing.TestContainer
import io.github.mrewyorg.botge.testing.catalogJson
import io.github.mrewyorg.botge.testing.installFakeEmoteImages
import io.github.mrewyorg.botge.testing.resetFakeEmoteImages
import io.github.mrewyorg.botge.testing.stateMessage
import org.junit.After
import org.junit.Before
import org.junit.Rule
import org.junit.Test
import org.junit.runner.RunWith
import org.robolectric.Shadows.shadowOf
import org.robolectric.annotation.Config
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

/** The Guess tab on Robolectric: rooms, rounds, guesses and leaving. */
@RunWith(AndroidJUnit4::class)
@Config(qualifiers = "w411dp-h914dp-xxhdpi")
class GuessFlowTest {
    @get:Rule
    val compose = createEmptyComposeRule()

    private val application: BotgeApplication = ApplicationProvider.getApplicationContext()
    private val container = TestContainer(signedIn = true)
    private val scenarios = mutableListOf<ActivityScenario<MainActivity>>()
    private val round =
        stateMessage("round", """"round":1,"remainingMs":20000,"hint":"K__W","image":"tok-1"""")

    @Before
    fun setUp() {
        installFakeEmoteImages(application)
        container.transport.route("/guilds", 200, GUILDS_JSON)
        container.transport.route("/catalog", 200, catalogJson(emptyList()))
        container.transport.route("/game/join", 200, TICKET_JSON)
    }

    @After
    fun reset() {
        scenarios.forEach(ActivityScenario<MainActivity>::close)
        scenarios.clear()
        resetFakeEmoteImages()
        application.containerOverride = null
    }

    private fun launch(): ActivityScenario<MainActivity> {
        container.selection.select("1")
        application.containerOverride = container
        val scenario = ActivityScenario.launch(MainActivity::class.java).also(scenarios::add)
        compose.onNodeWithTag("nav.Guess").performClick()
        return scenario
    }

    private fun waitForSocket(count: Int = 1): FakeRoomSocket {
        compose.waitUntil {
            container.rooms.sockets.size >= count &&
                container.rooms.latest.sent
                    .isNotEmpty()
        }
        return container.rooms.latest
    }

    private fun deliver(
        socket: FakeRoomSocket,
        message: String,
    ) {
        socket.deliver(message)
        compose.waitForIdle()
    }

    private fun createRoomInLobby(): FakeRoomSocket {
        launch()
        compose.onNodeWithTag("guess.create").performClick()
        val socket = waitForSocket()
        deliver(socket, stateMessage("lobby"))
        return socket
    }

    @Test
    fun playsAMatchFromLobbyToFinal() {
        val socket = createRoomInLobby()

        compose.onNodeWithTag("guess.codeLabel").assertIsDisplayed()
        compose.onNodeWithText("2 players are here.", substring = true).assertIsDisplayed()
        compose.onNodeWithTag("guess.start").performClick()
        compose.waitUntil { socket.sent.last() == """{"type":"start"}""" }

        deliver(socket, round)
        compose.onNodeWithTag("guess.hint").assertTextEquals("K _ _ W")
        compose.onNodeWithTag("guess.image").assertIsDisplayed()
        compose.onNodeWithTag("guess.send").assertIsNotEnabled()
        compose.onNodeWithTag("guess.field").performTextInput("KEKWait")
        compose.onNodeWithTag("guess.field").assertTextEquals("KEKW")
        compose.onNodeWithTag("guess.send").assertIsEnabled().performClick()
        compose.waitUntil { "guess" in socket.sent.last() }
        assertEquals("""{"type":"guess","text":"KEKW"}""", socket.sent.last())

        deliver(socket, """{"type":"wrong"}""")
        deliver(
            socket,
            stateMessage("reveal", """"round":1,"answer":"KEKW","winner":"42","points":3"""),
        )
        compose.onNodeWithText("You got it: KEKW (+3).").assertIsDisplayed()

        deliver(socket, stateMessage("final", """"round":5"""))
        compose.onNodeWithText("Match over. You win.").assertIsDisplayed()
        compose.onNodeWithText("Play again").assertIsDisplayed()
        compose.onNodeWithTag("guess.score.9001").assertIsDisplayed()
        compose.onNodeWithTag("guess.leave").performClick()
        compose.onNodeWithTag("guess.create").assertIsDisplayed()
        assertTrue(socket.isClosed)
    }

    @Test
    fun phonesKeepTheKeyboardDownWhenARoundStarts() {
        val socket = createRoomInLobby()

        deliver(socket, round)

        compose.onNodeWithTag("guess.field").assertIsNotFocused()
    }

    @Test
    @Config(qualifiers = "w800dp-h1280dp-xhdpi")
    fun wideWindowsFocusTheFieldWhenARoundStarts() {
        val socket = createRoomInLobby()

        deliver(socket, round)

        compose.onNodeWithTag("guess.field").assertIsFocused()
    }

    @Test
    fun confirmsLeavingAMatch() {
        val socket = createRoomInLobby()
        deliver(socket, round)

        Espresso.pressBack()
        compose.onNodeWithText("Leave the match?").assertIsDisplayed()
        compose.onNodeWithText("Cancel").performClick()
        compose.onNodeWithTag("guess.hint").assertIsDisplayed()
        compose.onNodeWithTag("guess.leave").performClick()
        compose.onNodeWithTag("guess.confirmLeave").performClick()

        compose.onNodeWithTag("guess.create").assertIsDisplayed()
    }

    @Test
    fun joinsByCodeAndRetriesAfterTheRoomRefuses() {
        launch()
        compose.onNodeWithTag("guess.join").assertIsNotEnabled()
        compose.onNodeWithTag("guess.code").performTextInput("k7qf2m")
        compose.onNodeWithTag("guess.join").performClick()
        compose.onNodeWithText("Room K7QF2M").assertIsDisplayed()
        val socket = waitForSocket()
        compose.onNodeWithText("Joining room K7QF2M").assertIsDisplayed()

        deliver(socket, """{"type":"error","message":"This room is full."}""")
        compose.onNodeWithText("This room is full.").assertIsDisplayed()
        compose.onNodeWithTag("guess.retry").performClick()

        deliver(waitForSocket(count = 2), stateMessage("lobby"))
        compose.onNodeWithTag("guess.start").assertIsDisplayed()
        assertEquals(2, container.rooms.urls.size)
        assertTrue(container.rooms.urls.all { it.endsWith("/game/ws") })
    }

    @Test
    fun saysAWrongGuessAndKeepsItThroughARotation() {
        val scenario = launch()
        compose.onNodeWithTag("guess.create").performClick()
        val socket = waitForSocket()
        deliver(socket, round)
        compose.onNodeWithTag("guess.field").performTextInput("PEPE")
        compose.onNodeWithTag("guess.send").performClick()
        deliver(socket, """{"type":"wrong"}""")
        compose.onNodeWithTag("guess.status").assertTextEquals("Not it. Try again.")

        scenario.recreate()

        compose.onNodeWithTag("guess.status").assertTextEquals("Not it. Try again.")
    }

    @Test
    fun asksForNotificationsOncePerRoom() {
        val scenario = launch()
        compose.onNodeWithTag("guess.create").performClick()
        waitForSocket()
        compose.waitForIdle()
        scenario.onActivity { activity ->
            assertEquals(
                NOTIFICATION_PERMISSION,
                shadowOf(activity).lastRequestedPermission?.requestedPermissions?.single(),
            )
        }

        scenario.recreate()
        compose.waitForIdle()
        compose.onNodeWithTag("nav.Emotes").performClick()
        compose.onNodeWithTag("nav.Guess").performClick()
        compose.waitForIdle()

        scenario.onActivity { activity ->
            assertNull(shadowOf(activity).lastRequestedPermission)
        }
    }

    private companion object {
        /** The permission Android 13 and later need for notifications; tests run on 36. */
        const val NOTIFICATION_PERMISSION = "android.permission.POST_NOTIFICATIONS"
    }
}
