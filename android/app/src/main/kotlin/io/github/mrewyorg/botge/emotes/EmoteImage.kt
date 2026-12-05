package io.github.mrewyorg.botge.emotes

import android.provider.Settings
import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.layout.ContentScale
import androidx.compose.ui.platform.LocalContext
import androidx.compose.ui.semantics.clearAndSetSemantics
import androidx.compose.ui.text.style.TextAlign
import coil3.compose.SubcomposeAsyncImage
import coil3.gif.repeatCount
import coil3.request.ImageRequest
import io.github.mrewyorg.botge.core.api.CatalogEmote
import io.github.mrewyorg.botge.core.emotes.EmoteImageUrl

/**
 * An emote image that plays its animation, or shows its first frame when the user turned
 * animations off in the system settings.
 *
 * @param emote The emote.
 * @param modifier Modifier for the image, which sets its size.
 * @param isPreview Whether to load the largest image instead of the grid image.
 * @param isDecorative Whether the emote's name is already shown beside the image, so that
 *   accessibility services read it once.
 */
@Composable
fun EmoteImage(
    emote: CatalogEmote,
    modifier: Modifier = Modifier,
    isPreview: Boolean = false,
    isDecorative: Boolean = false,
) {
    val context = LocalContext.current
    val url = if (isPreview) EmoteImageUrl.preview(emote) else EmoteImageUrl.tile(emote)
    val animates =
        remember(context) {
            Settings.Global.getFloat(
                context.contentResolver,
                Settings.Global.ANIMATOR_DURATION_SCALE,
                1f,
            ) != 0f
        }
    val request =
        remember(url, animates) {
            ImageRequest
                .Builder(context)
                .data(url)
                .apply { if (!animates) repeatCount(0) }
                .build()
        }
    SubcomposeAsyncImage(
        model = request,
        contentDescription = emote.name.takeUnless { isDecorative },
        contentScale = ContentScale.Fit,
        modifier = modifier,
        loading = { Fallback(emote, isLoading = true, isDecorative = isDecorative) },
        error = { Fallback(emote, isLoading = false, isDecorative = isDecorative) },
    )
}

@Composable
private fun Fallback(
    emote: CatalogEmote,
    isLoading: Boolean,
    isDecorative: Boolean,
    modifier: Modifier = Modifier,
) {
    val semantics = if (isDecorative) Modifier.clearAndSetSemantics {} else Modifier
    Box(
        modifier =
            modifier.then(semantics).background(
                MaterialTheme.colorScheme.surfaceContainerHighest,
                MaterialTheme.shapes.small,
            ),
        contentAlignment = Alignment.Center,
    ) {
        if (!isLoading) {
            Text(
                text = emote.name.take(2),
                style = MaterialTheme.typography.labelLarge,
                color = MaterialTheme.colorScheme.onSurfaceVariant,
                textAlign = TextAlign.Center,
                maxLines = 1,
            )
        }
    }
}
