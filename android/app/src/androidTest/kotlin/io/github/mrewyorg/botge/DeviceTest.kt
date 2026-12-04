package io.github.mrewyorg.botge

import android.os.Build
import android.os.ParcelFileDescriptor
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

    @Test
    fun launchesToLoginOrConfiguration() {
        compose.waitUntil(TIMEOUT_MILLIS) {
            val tags = listOf("login.discord", "config.error")
            tags.any(::hasNode)
        }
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
     * that the app sees it and still offers login. Skipped where the device lacks the mode.
     */
    @Test
    fun followsAdvancedProtection() {
        assumeTrue(Build.VERSION.SDK_INT >= Build.VERSION_CODES.BAKLAVA)
        shell("cmd advanced_protection set-protection-enabled true")
        try {
            assumeTrue(shell("cmd advanced_protection is-protection-enabled").contains("true"))
            assertTrue(SystemAdvancedProtection(application).isEnabled.value)
            // The app's own status follows through the system callback.
            compose.waitUntil(TIMEOUT_MILLIS) {
                application.container.advancedProtection.isEnabled.value
            }
            if (hasNode("login.discord")) {
                compose.waitUntil(TIMEOUT_MILLIS) { hasNode("login.advancedProtection") }
                compose.onNodeWithTag("login.advancedProtection").performScrollTo()
                compose.onNodeWithTag("login.discord").assertIsEnabled()
            }
        } finally {
            shell("cmd advanced_protection set-protection-enabled false")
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
    }
}
