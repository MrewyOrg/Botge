package io.github.mrewyorg.botge.screenshots

import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import androidx.compose.ui.test.junit4.v2.createComposeRule
import androidx.compose.ui.test.onRoot
import com.github.takahirom.roborazzi.captureRoboImage
import io.github.mrewyorg.botge.app.ConfigurationErrorScreen
import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.SharedGuild
import io.github.mrewyorg.botge.core.auth.LoginFailure
import io.github.mrewyorg.botge.core.config.ConfigurationError
import io.github.mrewyorg.botge.login.LoginError
import io.github.mrewyorg.botge.login.LoginScreen
import io.github.mrewyorg.botge.login.LoginUiState
import io.github.mrewyorg.botge.servers.ServersScreen
import io.github.mrewyorg.botge.servers.ServersUiState
import io.github.mrewyorg.botge.ui.BotgeTheme
import org.junit.Before
import org.junit.Rule
import org.junit.Test
import org.junit.runner.RunWith
import org.robolectric.ParameterizedRobolectricTestRunner
import org.robolectric.RuntimeEnvironment
import org.robolectric.annotation.Config
import org.robolectric.annotation.GraphicsMode

/**
 * Renders every screen on a phone and a tablet, in light and dark, with Botge's own colors.
 *
 * Record reviewed images with `botge-dev android screenshots --record`; CI compares against them.
 */
@RunWith(ParameterizedRobolectricTestRunner::class)
@GraphicsMode(GraphicsMode.Mode.NATIVE)
@Config(sdk = [36])
class ScreenshotTest(
    private val device: Device,
    private val isDark: Boolean,
) {
    @get:Rule
    val compose = createComposeRule()

    private val appearance: String
        get() = if (isDark) "dark" else "light"

    @Before
    fun configureDevice() {
        RuntimeEnvironment.setQualifiers(device.qualifiers)
        if (isDark) {
            RuntimeEnvironment.setQualifiers("+night")
        }
    }

    private fun setThemedContent(content: @Composable () -> Unit) {
        compose.setContent {
            BotgeTheme(
                darkTheme = isDark,
                dynamicColor = false,
                content = content,
            )
        }
    }

    private fun save(name: String) {
        compose
            .onRoot()
            .captureRoboImage("src/test/screenshots/${name}_${device.label}_$appearance.png")
    }

    private fun capture(
        name: String,
        content: @Composable () -> Unit,
    ) {
        setThemedContent(content)
        save(name)
    }

    @Test
    fun login() =
        capture("login") { LoginScreen(LoginUiState(), isAdvancedProtectionOn = false, {}) }

    @Test
    fun loginWithErrorUnderAdvancedProtection() =
        capture("login_error_advanced_protection") {
            LoginScreen(
                LoginUiState(error = LoginError.Discord(LoginFailure.Network)),
                isAdvancedProtectionOn = true,
                {},
            )
        }

    @Test
    fun loginInProgress() =
        capture("login_in_progress") {
            LoginScreen(LoginUiState(isSigningIn = true), isAdvancedProtectionOn = false, {})
        }

    @Test
    fun servers() =
        capture("servers") {
            ServersScreen(
                ServersUiState(guilds = GUILDS, hasLoaded = true, selectedId = "2"),
                {},
                {},
                {},
            )
        }

    @Test
    fun serversEmpty() =
        capture("servers_empty") { ServersScreen(ServersUiState(hasLoaded = true), {}, {}, {}) }

    @Test
    fun serversFailed() =
        capture("servers_failed") {
            ServersScreen(ServersUiState(failure = ApiError.Network), {}, {}, {})
        }

    @Test
    fun serversLoading() =
        capture("servers_loading") {
            ServersScreen(ServersUiState(isRefreshing = true), {}, {}, {})
        }

    @Test
    fun configurationErrors() {
        var shown by mutableStateOf(ConfigurationError.MissingApiBaseUrl)
        setThemedContent { ConfigurationErrorScreen(shown) }
        ConfigurationError.entries.forEach { error ->
            shown = error
            save("config_${error.name}")
        }
    }

    /**
     * A screen size to render.
     *
     * @property label The file name part.
     * @property qualifiers Robolectric resource qualifiers for the size and density.
     */
    enum class Device(
        val label: String,
        val qualifiers: String,
    ) {
        Phone("phone", "w411dp-h914dp-normal-long-notround-any-420dpi-keyshidden-nonav"),
        Tablet("tablet", "w1280dp-h800dp-large-long-notround-any-240dpi-keyshidden-nonav"),
    }

    private companion object {
        val GUILDS =
            listOf(
                SharedGuild("1", "Botge Lounge", isAdministrator = true),
                SharedGuild("2", "Emote Workshop"),
                SharedGuild("3", "😀 Late Night Gaming Club With A Very Long Server Name"),
            )

        @JvmStatic
        @ParameterizedRobolectricTestRunner.Parameters(name = "{0}, dark={1}")
        fun parameters(): List<Array<Any>> =
            Device.entries.flatMap { device -> listOf(false, true).map { arrayOf(device, it) } }
    }
}
