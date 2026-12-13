package io.github.mrewyorg.botge.emotes

import android.app.Application
import android.provider.Settings
import androidx.compose.foundation.layout.size
import androidx.compose.ui.Modifier
import androidx.compose.ui.test.assertIsDisplayed
import androidx.compose.ui.test.junit4.v2.createComposeRule
import androidx.compose.ui.test.onNodeWithText
import androidx.compose.ui.unit.dp
import androidx.test.core.app.ApplicationProvider
import androidx.test.ext.junit.runners.AndroidJUnit4
import coil3.ImageLoader
import coil3.SingletonImageLoader
import coil3.annotation.DelicateCoilApi
import coil3.gif.repeatCount
import coil3.intercept.Interceptor
import coil3.request.ImageRequest
import io.github.mrewyorg.botge.testing.emote
import io.github.mrewyorg.botge.testing.resetFakeEmoteImages
import kotlinx.coroutines.awaitCancellation
import org.junit.After
import org.junit.Before
import org.junit.Rule
import org.junit.Test
import org.junit.runner.RunWith
import java.util.concurrent.atomic.AtomicReference
import kotlin.test.assertEquals

/** Emote images show a placeholder while loading and the name when the image is refused. */
@RunWith(AndroidJUnit4::class)
class EmoteImageTest {
    @get:Rule
    val compose = createComposeRule()

    private val application: Application = ApplicationProvider.getApplicationContext()
    private var previousAnimatorScale: Float = 1f

    @Before
    fun saveAnimatorScale() {
        previousAnimatorScale =
            Settings.Global.getFloat(
                application.contentResolver,
                Settings.Global.ANIMATOR_DURATION_SCALE,
                1f,
            )
    }

    @After
    fun restoreGlobals() {
        Settings.Global.putFloat(
            application.contentResolver,
            Settings.Global.ANIMATOR_DURATION_SCALE,
            previousAnimatorScale,
        )
        resetFakeEmoteImages()
    }

    @OptIn(DelicateCoilApi::class)
    private fun installLoader(interceptor: Interceptor) {
        SingletonImageLoader.setUnsafe(
            ImageLoader.Builder(application).components { add(interceptor) }.build(),
        )
    }

    @Test
    fun showsTheNameWhenThePathIsRefused() {
        installLoader { chain -> chain.proceed() }
        compose.setContent {
            EmoteImage(
                emote(1, "KEKW").copy(image = "https://evil.example/x.png", preview = null),
                Modifier.size(56.dp),
            )
        }

        compose.onNodeWithText("KE").assertIsDisplayed()
    }

    @Test
    fun waitsQuietlyWhileLoadingWithAnimationsOff() {
        Settings.Global.putFloat(
            application.contentResolver,
            Settings.Global.ANIMATOR_DURATION_SCALE,
            0f,
        )
        val capturedRequest = AtomicReference<ImageRequest?>()
        installLoader { chain ->
            capturedRequest.set(chain.request)
            awaitCancellation()
        }
        compose.setContent { EmoteImage(emote(2, "Pepe"), Modifier.size(56.dp), isPreview = true) }

        compose.waitUntil { capturedRequest.get() != null }
        assertEquals(0, capturedRequest.get()?.repeatCount)
        compose.onNodeWithText("Pe").assertDoesNotExist()
    }
}
