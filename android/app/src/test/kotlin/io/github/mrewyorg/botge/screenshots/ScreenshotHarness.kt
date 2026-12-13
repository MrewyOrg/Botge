package io.github.mrewyorg.botge.screenshots

import androidx.compose.runtime.Composable
import androidx.compose.ui.test.junit4.v2.createComposeRule
import androidx.compose.ui.test.onRoot
import com.github.takahirom.roborazzi.ExperimentalRoborazziApi
import com.github.takahirom.roborazzi.captureRoboImage
import com.github.takahirom.roborazzi.captureScreenRoboImage
import io.github.mrewyorg.botge.testing.installFakeEmoteImages
import io.github.mrewyorg.botge.testing.resetFakeEmoteImages
import io.github.mrewyorg.botge.ui.BotgeTheme
import org.junit.After
import org.junit.Before
import org.junit.Rule
import org.robolectric.RuntimeEnvironment
import java.util.Locale
import java.util.TimeZone

/**
 * Renders screens on one device in one appearance, with Botge's own colors, and saves them as
 * Roborazzi images under `src/test/screenshots`.
 *
 * Record reviewed images with `botge-dev android screenshots --record`; CI compares against them.
 */
abstract class ScreenshotHarness(
    private val device: Device,
    private val isDark: Boolean,
) {
    @get:Rule
    val compose = createComposeRule()

    private var previousLocale: Locale? = null
    private var previousTimeZone: TimeZone? = null

    private val appearance: String
        get() = if (isDark) "dark" else "light"

    @Before
    fun configureDevice() {
        previousLocale = Locale.getDefault()
        previousTimeZone = TimeZone.getDefault()
        Locale.setDefault(Locale.US)
        TimeZone.setDefault(TimeZone.getTimeZone("UTC"))
        installFakeEmoteImages(RuntimeEnvironment.getApplication())
        RuntimeEnvironment.setQualifiers(device.qualifiers)
        if (isDark) {
            RuntimeEnvironment.setQualifiers("+night")
        }
    }

    @After
    fun tearDown() {
        resetFakeEmoteImages()
        previousLocale?.let(Locale::setDefault)
        previousTimeZone?.let(TimeZone::setDefault)
    }

    protected fun setThemedContent(content: @Composable () -> Unit) {
        compose.setContent {
            BotgeTheme(
                darkTheme = isDark,
                dynamicColor = false,
                content = content,
            )
        }
    }

    protected fun save(name: String) {
        compose
            .onRoot()
            .captureRoboImage("src/test/screenshots/${name}_${device.label}_$appearance.png")
    }

    /** Saves every window, so sheets and dialogs above the screen are included. */
    @OptIn(ExperimentalRoborazziApi::class)
    protected fun saveScreen(name: String) {
        compose.waitForIdle()
        captureScreenRoboImage("src/test/screenshots/${name}_${device.label}_$appearance.png")
    }

    protected fun capture(
        name: String,
        content: @Composable () -> Unit,
    ) {
        setThemedContent(content)
        save(name)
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

    companion object {
        /** Every device, light and dark. */
        fun parameters(): List<Array<Any>> =
            Device.entries.flatMap { device -> listOf(false, true).map { arrayOf(device, it) } }
    }
}
