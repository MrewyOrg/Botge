package io.github.mrewyorg.botge.security

import androidx.test.core.app.ApplicationProvider
import androidx.test.ext.junit.runners.AndroidJUnit4
import org.junit.Test
import org.junit.runner.RunWith
import org.robolectric.annotation.Config
import kotlin.test.assertFalse

@RunWith(AndroidJUnit4::class)
class SystemAdvancedProtectionTest {
    @Test
    fun isOffOnTheTestDevice() {
        assertFalse(
            SystemAdvancedProtection(ApplicationProvider.getApplicationContext()).isEnabled.value,
        )
    }

    @Test
    @Config(sdk = [28])
    fun isOffBeforeAndroid16() {
        assertFalse(
            SystemAdvancedProtection(ApplicationProvider.getApplicationContext()).isEnabled.value,
        )
    }
}
