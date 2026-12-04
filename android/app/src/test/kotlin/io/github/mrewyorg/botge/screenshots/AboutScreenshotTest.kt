package io.github.mrewyorg.botge.screenshots

import io.github.mrewyorg.botge.about.AboutScreen
import io.github.mrewyorg.botge.about.LegalDocument
import io.github.mrewyorg.botge.about.LegalDocumentScreen
import io.github.mrewyorg.botge.about.LegalDocuments
import kotlinx.coroutines.runBlocking
import org.junit.Test
import org.junit.runner.RunWith
import org.robolectric.ParameterizedRobolectricTestRunner
import org.robolectric.RuntimeEnvironment
import org.robolectric.annotation.Config
import org.robolectric.annotation.GraphicsMode

/** Renders About & legal and a bundled document on a phone and a tablet, in light and dark. */
@RunWith(ParameterizedRobolectricTestRunner::class)
@GraphicsMode(GraphicsMode.Mode.NATIVE)
@Config(sdk = [36])
class AboutScreenshotTest(
    device: Device,
    isDark: Boolean,
) : ScreenshotHarness(device, isDark) {
    @Test
    fun about() = capture("about") { AboutScreen("0.1.0 (1)", onOpen = {}, onBack = {}) }

    @Test
    fun privacyPolicy() {
        val assets = RuntimeEnvironment.getApplication().assets
        val text = runBlocking { LegalDocuments(assets).read(LegalDocument.Privacy) }
        capture("legal_privacy") { LegalDocumentScreen(LegalDocument.Privacy, text, onBack = {}) }
    }

    @Test
    fun loadingDocument() =
        capture("legal_loading") { LegalDocumentScreen(LegalDocument.Terms, null, onBack = {}) }

    private companion object {
        @JvmStatic
        @ParameterizedRobolectricTestRunner.Parameters(name = "{0}, dark={1}")
        fun parameters(): List<Array<Any>> = ScreenshotHarness.parameters()
    }
}
