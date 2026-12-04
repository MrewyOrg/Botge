package io.github.mrewyorg.botge.guess

import android.Manifest
import android.app.Notification
import android.app.NotificationManager
import android.os.Build
import androidx.test.core.app.ApplicationProvider
import androidx.test.ext.junit.runners.AndroidJUnit4
import androidx.test.filters.SdkSuppress
import io.github.mrewyorg.botge.app.BotgeApplication
import io.github.mrewyorg.botge.core.api.SharedGuild
import io.github.mrewyorg.botge.core.game.MatchProgress
import org.junit.Test
import org.junit.runner.RunWith
import org.robolectric.Shadows.shadowOf
import org.robolectric.annotation.Config
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

/** The match notification: its text, countdown, lock-screen version and removal. */
@RunWith(AndroidJUnit4::class)
@Config(sdk = [Build.VERSION_CODES.TIRAMISU])
@SdkSuppress(minSdkVersion = Build.VERSION_CODES.TIRAMISU)
class SystemGuessNotifierTest {
    private val application: BotgeApplication = ApplicationProvider.getApplicationContext()
    private val manager = application.getSystemService(NotificationManager::class.java)
    private val guild = SharedGuild("1", "Botge Lounge")
    private val notifier = SystemGuessNotifier(application, clock = { NOW })

    private val posted: List<Notification>
        get() = shadowOf(manager).allNotifications

    private val Notification.text: String
        get() = extras.getCharSequence(Notification.EXTRA_TEXT).toString()

    @Test
    fun showsTheRoundScoreAndCountdown() {
        shadowOf(application).grantPermissions(Manifest.permission.POST_NOTIFICATIONS)

        notifier.show(guild, MatchProgress(2, 5, 9_000, 7, 1, 3))

        val notification = posted.single()
        val extras = notification.extras
        assertEquals("Guess in Botge Lounge", extras.getString(Notification.EXTRA_TITLE))
        assertEquals("Round 2 of 5 · 7 points · place 1 of 3", notification.text)
        assertEquals(NOW + 9_000, notification.`when`)
        assertTrue(extras.getBoolean(Notification.EXTRA_SHOW_CHRONOMETER))
        assertTrue(notification.flags and Notification.FLAG_ONGOING_EVENT != 0)
        assertEquals(Notification.VISIBILITY_PRIVATE, notification.visibility)
        val public = assertNotNull(notification.publicVersion)
        assertEquals("Botge Guess", public.extras.getString(Notification.EXTRA_TITLE))
        assertEquals("Round 2 of 5", public.text)

        notifier.show(guild, MatchProgress(3, 5, null, null, null, 3))
        val between = posted.single()
        assertEquals("Round 3 of 5", between.text)
        assertTrue(!between.extras.getBoolean(Notification.EXTRA_SHOW_CHRONOMETER))

        notifier.cancel(guild.id)
        assertTrue(posted.isEmpty())
    }

    @Test
    fun staysQuietWithoutPermission() {
        shadowOf(application).denyPermissions(Manifest.permission.POST_NOTIFICATIONS)

        notifier.show(guild, MatchProgress(1, 5, 20_000, 0, 1, 1))

        assertTrue(posted.isEmpty())
    }

    private companion object {
        const val NOW = 1_000_000L
    }
}
