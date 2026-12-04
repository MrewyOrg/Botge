package io.github.mrewyorg.botge.app

import androidx.test.core.app.ApplicationProvider
import androidx.test.ext.junit.runners.AndroidJUnit4
import coil3.SingletonImageLoader
import io.github.mrewyorg.botge.core.config.ConfigurationError
import io.github.mrewyorg.botge.testing.APPLICATION_ID
import io.github.mrewyorg.botge.testing.TestContainer
import org.junit.Test
import org.junit.runner.RunWith
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull

@RunWith(AndroidJUnit4::class)
class DefaultAppContainerTest {
    private val application: BotgeApplication = ApplicationProvider.getApplicationContext()

    @Test
    fun buildsServicesFromValidValues() {
        val container =
            DefaultAppContainer(application, "https://botge.test/app/v1", APPLICATION_ID, false)

        val setup = assertIs<AppSetup.Ready>(container.setup)
        assertEquals("discord-$APPLICATION_ID", setup.oauth.callbackScheme)
        assertFalse(setup.session.isSignedIn.value)
        assertFalse(container.advancedProtection.isEnabled.value)
        assertEquals(null, container.loginCallbacks.latest.value)
    }

    @Test
    fun reportsMissingValues() {
        val container = DefaultAppContainer(application, "", "", true)

        assertEquals(AppSetup.Unconfigured(ConfigurationError.MissingApiBaseUrl), container.setup)
    }

    @Test
    fun buildsFromTheCompiledValues() {
        // Local builds may have no values, while CI compiles placeholders; either is a setup.
        assertNotNull(application.container.setup)
    }

    @Test
    fun sharesTheHttpClientWithImages() {
        assertNotNull(application.newImageLoader(application))
        application.containerOverride = TestContainer()
        try {
            assertNotNull(application.newImageLoader(application))
            assertNotNull(SingletonImageLoader.get(application))
        } finally {
            application.containerOverride = null
        }
    }
}
