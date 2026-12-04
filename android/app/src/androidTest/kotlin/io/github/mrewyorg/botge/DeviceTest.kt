package io.github.mrewyorg.botge

import android.os.Build
import android.os.ParcelFileDescriptor
import android.util.Log
import androidx.compose.ui.test.assertIsEnabled
import androidx.compose.ui.test.hasTestTag
import androidx.compose.ui.test.junit4.v2.createAndroidComposeRule
import androidx.compose.ui.test.onNodeWithTag
import androidx.compose.ui.test.performScrollTo
import androidx.test.core.app.ApplicationProvider
import androidx.test.ext.junit.runners.AndroidJUnit4
import androidx.test.platform.app.InstrumentationRegistry
import io.github.mrewyorg.botge.app.BotgeApplication
import io.github.mrewyorg.botge.app.MainActivity
import io.github.mrewyorg.botge.core.config.AppConfiguration
import io.github.mrewyorg.botge.core.config.InvalidConfigurationException
import io.github.mrewyorg.botge.security.AndroidKeystoreKey
import io.github.mrewyorg.botge.security.KeystoreSecretStore
import io.github.mrewyorg.botge.security.SystemAdvancedProtection
import org.junit.Assume.assumeTrue
import org.junit.Rule
import org.junit.Test
import org.junit.runner.RunWith
import kotlin.test.assertContentEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

/** Checks on a real device or emulator: the Keystore, Advanced Protection and app launch. */
@RunWith(AndroidJUnit4::class)
class DeviceTest {
    @get:Rule
    val compose = createAndroidComposeRule<MainActivity>()

    private val application: BotgeApplication = ApplicationProvider.getApplicationContext()

    /**
     * The app opens on the login screen when the compiled values are valid, as in CI, and on the
     * screen naming the missing setting otherwise.
     */
    @Test
    fun launchesToLoginOrConfiguration() {
        val isConfigured =
            try {
                AppConfiguration.from(
                    BuildConfig.API_BASE_URL,
                    BuildConfig.DISCORD_APPLICATION_ID,
                    BuildConfig.DEBUG,
                )
                true
            } catch (_: InvalidConfigurationException) {
                false
            }
        val expected = if (isConfigured) "login.discord" else "config.error"
        compose.waitUntil(TIMEOUT_MILLIS) { hasNode(expected) }
    }

    @Test
    fun keystoreStoreRoundTripsWithTheHardwareKey() {
        val store =
            KeystoreSecretStore(application.noBackupFilesDir) { AndroidKeystoreKey.getOrCreate() }
        store.write("secret".toByteArray(), "device.test")
        try {
            assertContentEquals("secret".toByteArray(), store.read("device.test"))
        } finally {
            store.delete("device.test")
        }
        assertNull(store.read("device.test"))
    }

    /**
     * Turns Advanced Protection on through the shell, as a user would in Settings, and checks
     * that the app sees it and still offers login.
     *
     * Skipped where the device lacks the mode, unless the `requireAdvancedProtection`
     * instrumentation argument is `true`, as in CI, where a skip fails instead.
     */
    @Test
    fun followsAdvancedProtection() {
        require(Build.VERSION.SDK_INT >= Build.VERSION_CODES.BAKLAVA) {
            "Advanced Protection needs Android 16; this device runs API ${Build.VERSION.SDK_INT}."
        }
        val enabling = shell("cmd advanced_protection set-protection-enabled true")
        try {
            val status = shell("cmd advanced_protection is-protection-enabled")
            require(status.contains("true")) {
                "Advanced Protection did not turn on: '${enabling.trim()}', status '${status.trim()}'."
            }
            assertTrue(SystemAdvancedProtection(application).isEnabled.value)
            // The app's own status follows through the system callback.
            compose.waitUntil(TIMEOUT_MILLIS) {
                application.container.advancedProtection.isEnabled.value
            }
            require(!isRequired || hasNode("login.discord")) {
                "CI builds with placeholder values, so the login screen must show."
            }
            if (hasNode("login.discord")) {
                compose.waitUntil(TIMEOUT_MILLIS) { hasNode("login.advancedProtection") }
                compose.onNodeWithTag("login.advancedProtection").performScrollTo()
                compose.onNodeWithTag("login.discord").assertIsEnabled()
            }
            // Info messages are loggable by default; CI reads this line from logcat.
            if (Log.isLoggable(LOG_TAG, Log.INFO)) {
                Log.i(LOG_TAG, "$RAN_MESSAGE; login screen checked: ${hasNode("login.discord")}")
            }
        } finally {
            shell("cmd advanced_protection set-protection-enabled false")
        }
    }

    /** Fails when CI requires the check, and skips the test otherwise. */
    private fun require(
        condition: Boolean,
        message: () -> String,
    ) {
        if (isRequired) {
            assertTrue(condition, message())
        } else {
            assumeTrue(message(), condition)
        }
    }

    private fun shell(command: String): String {
        val descriptor =
            InstrumentationRegistry.getInstrumentation().uiAutomation.executeShellCommand(command)
        return ParcelFileDescriptor.AutoCloseInputStream(descriptor).use {
            it.readBytes().decodeToString()
        }
    }

    private fun hasNode(tag: String): Boolean =
        compose.onAllNodes(hasTestTag(tag)).fetchSemanticsNodes().isNotEmpty()

    private companion object {
        const val TIMEOUT_MILLIS = 10_000L

        /** Logcat tag CI searches for the confirmation line. */
        const val LOG_TAG = "BotgeDeviceTest"

        /** Logged once the Advanced Protection checks passed with the mode on. */
        const val RAN_MESSAGE = "Advanced Protection test ran with the mode on"

        /** Whether CI asked for the Advanced Protection test to fail instead of skipping. */
        val isRequired: Boolean
            get() {
                val arguments = InstrumentationRegistry.getArguments()
                return arguments.getString("requireAdvancedProtection") == "true"
            }
    }
}
