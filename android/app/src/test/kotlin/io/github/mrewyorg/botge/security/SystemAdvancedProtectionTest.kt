package io.github.mrewyorg.botge.security

import android.app.Application
import android.os.Build
import android.os.Looper
import android.security.advancedprotection.AdvancedProtectionManager
import androidx.annotation.RequiresApi
import androidx.test.core.app.ApplicationProvider
import androidx.test.ext.junit.runners.AndroidJUnit4
import androidx.test.filters.SdkSuppress
import org.junit.Test
import org.junit.runner.RunWith
import org.robolectric.Shadows.shadowOf
import org.robolectric.annotation.Config
import org.robolectric.shadow.api.Shadow
import org.robolectric.util.ReflectionHelpers
import org.robolectric.util.ReflectionHelpers.ClassParameter
import kotlin.test.assertFalse
import kotlin.test.assertTrue

@RunWith(AndroidJUnit4::class)
class SystemAdvancedProtectionTest {
    private val application: Application = ApplicationProvider.getApplicationContext()

    /** Turns the mode on or off as the system would, which notifies registered callbacks. */
    @RequiresApi(Build.VERSION_CODES.BAKLAVA)
    private fun setProtection(isEnabled: Boolean) {
        val manager = application.getSystemService(AdvancedProtectionManager::class.java)
        ReflectionHelpers.callInstanceMethod<Unit>(
            Shadow.extract(manager),
            "setAdvancedProtectionEnabled",
            ClassParameter.from(Boolean::class.javaPrimitiveType, isEnabled),
        )
        shadowOf(Looper.getMainLooper()).idle()
    }

    @Test
    @Config(sdk = [Build.VERSION_CODES.BAKLAVA])
    @SdkSuppress(minSdkVersion = Build.VERSION_CODES.BAKLAVA)
    fun readsTheModeAtStart() {
        setProtection(true)

        assertTrue(SystemAdvancedProtection(application).isEnabled.value)
    }

    @Test
    @Config(sdk = [Build.VERSION_CODES.BAKLAVA])
    @SdkSuppress(minSdkVersion = Build.VERSION_CODES.BAKLAVA)
    fun followsTheModeWhenItChanges() {
        val protection = SystemAdvancedProtection(application)
        assertFalse(protection.isEnabled.value)

        setProtection(true)
        assertTrue(protection.isEnabled.value)

        setProtection(false)
        assertFalse(protection.isEnabled.value)
    }

    @Test
    @Config(sdk = [28])
    fun isOffBeforeAndroid16() {
        assertFalse(SystemAdvancedProtection(application).isEnabled.value)
    }
}
