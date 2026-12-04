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
import coil3.intercept.Interceptor
import coil3.request.ImageResult
import io.github.mrewyorg.botge.testing.emote
import kotlinx.coroutines.awaitCancellation
import org.junit.Rule
import org.junit.Test
import org.junit.runner.RunWith

/** Emote images show a placeholder while loading and the name when the image is refused. */
@RunWith(AndroidJUnit4::class)
class EmoteImageTest {
    @get:Rule
    val compose = createComposeRule()

    private val application: Application = ApplicationProvider.getApplicationContext()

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
        installLoader(
            object : Interceptor {
                override suspend fun intercept(chain: Interceptor.Chain): ImageResult =
                    awaitCancellation()
            },
        )
        compose.setContent { EmoteImage(emote(2, "Pepe"), Modifier.size(56.dp), isPreview = true) }

        compose.onNodeWithText("Pe").assertDoesNotExist()
    }
}
