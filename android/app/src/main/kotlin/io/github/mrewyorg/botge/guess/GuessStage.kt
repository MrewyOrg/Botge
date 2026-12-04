package io.github.mrewyorg.botge.guess

import android.os.Build
import android.os.SystemClock
import android.provider.Settings
import androidx.compose.animation.core.Animatable
import androidx.compose.animation.core.LinearEasing
import androidx.compose.animation.core.tween
import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.CircularProgressIndicator
import androidx.compose.material3.Icon
import androidx.compose.material3.LinearProgressIndicator
import androidx.compose.material3.MaterialTheme
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.remember
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.BlurredEdgeTreatment
import androidx.compose.ui.draw.blur
import androidx.compose.ui.draw.clip
import androidx.compose.ui.graphics.FilterQuality
import androidx.compose.ui.layout.ContentScale
import androidx.compose.ui.platform.LocalContext
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.painterResource
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.unit.dp
import coil3.compose.AsyncImage
import coil3.gif.repeatCount
import coil3.memory.MemoryCache
import coil3.request.ImageRequest
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.game.GamePhase
import io.github.mrewyorg.botge.core.game.GameState
import io.github.mrewyorg.botge.core.game.roundBlur
import io.github.mrewyorg.botge.ui.Metrics
import kotlinx.coroutines.withContext
import kotlin.math.roundToInt

/** Side of the square image area. */
private val stageSize = 200.dp

/** Corner radius of the image area. */
private val stageCorner = 24.dp

/** Size of the lobby and trophy symbols. */
private val symbolSize = 64.dp

/** Image sizes, in pixels, that stand in for the blur where the system cannot blur. */
private val pixelSteps = listOf(8, 12, 16, 24, 32, 48, 64)

/**
 * The round image, blurred less as the round runs out, with the round's countdown bar.
 *
 * @param game The room state.
 * @param imageUrl The round image.
 * @param receivedAt When the state arrived, on the monotonic clock.
 * @param modifier Modifier for the stage.
 */
@Composable
fun GuessStage(
    game: GameState,
    imageUrl: String?,
    receivedAt: Long,
    modifier: Modifier = Modifier,
) {
    val left = roundProgress(game, receivedAt)
    Column(
        horizontalAlignment = Alignment.CenterHorizontally,
        verticalArrangement = Arrangement.spacedBy(Metrics.tightSpacing),
        modifier = modifier.fillMaxWidth().padding(vertical = Metrics.tightSpacing),
    ) {
        Box(
            contentAlignment = Alignment.Center,
            modifier =
                Modifier
                    .size(stageSize)
                    .clip(RoundedCornerShape(stageCorner))
                    .background(MaterialTheme.colorScheme.surfaceContainerHighest)
                    .testTag("guess.stage"),
        ) {
            Picture(game, imageUrl, left)
        }
        if (game.phase == GamePhase.Round && left != null) {
            val label = stringResource(R.string.guess_time_left)
            LinearProgressIndicator(
                progress = { left.value },
                modifier = Modifier.width(stageSize).semantics { contentDescription = label },
            )
        }
    }
}

/**
 * The image, a waiting indicator, or the game's symbol.
 *
 * @param game The room state.
 * @param imageUrl The round image.
 * @param left The share of the round left, while a round runs.
 */
@Composable
private fun Picture(
    game: GameState,
    imageUrl: String?,
    left: Animatable<Float, *>?,
) {
    when {
        game.phase == GamePhase.Round && imageUrl != null && left != null -> {
            val radius =
                roundBlur((left.value * game.roundMillis).toLong(), game.roundMillis.toLong())
            RoundImage(imageUrl, radius, stringResource(R.string.guess_blurred))
        }

        game.phase == GamePhase.Reveal && imageUrl != null -> {
            RoundImage(
                imageUrl,
                blur = null,
                stringResource(R.string.guess_emote, game.answer.orEmpty()),
            )
        }

        game.phase == GamePhase.Final || game.phase == GamePhase.Lobby ||
            game.phase == GamePhase.Reveal -> {
            Icon(
                painter =
                    painterResource(
                        if (game.phase ==
                            GamePhase.Final
                        ) {
                            R.drawable.ic_emoji_events
                        } else {
                            R.drawable.ic_videogame_asset
                        },
                    ),
                contentDescription = null,
                tint = MaterialTheme.colorScheme.primary,
                modifier = Modifier.size(symbolSize),
            )
        }

        else -> {
            CircularProgressIndicator()
        }
    }
}

/**
 * The share of the round left, counting down from when the state arrived, or `null` outside a
 * round. It ignores the system animation scale, since the game's timing must not change with it.
 *
 * @param game The room state.
 * @param receivedAt When the state arrived, on the monotonic clock.
 * @return The animated share, from 1 to 0.
 */
@Composable
private fun roundProgress(
    game: GameState,
    receivedAt: Long,
): Animatable<Float, *>? {
    val remaining = game.remainingMillis
    if (game.phase != GamePhase.Round || remaining == null || game.roundMillis <= 0) {
        return null
    }
    val left =
        remember(game.round, receivedAt) {
            val elapsed = (SystemClock.elapsedRealtime() - receivedAt).coerceAtLeast(0)
            val now = (remaining - elapsed).coerceAtLeast(0)
            Animatable(now.toFloat() / game.roundMillis) to now
        }
    LaunchedEffect(left) {
        withContext(RealTimeMotion) {
            left.first.animateTo(0f, tween(left.second.toInt(), easing = LinearEasing))
        }
    }
    return left.first
}

/**
 * The round image, blurred by [blur] when given; the first frame only when animations are off.
 *
 * @param url The image URL.
 * @param blur The blur radius in density-independent pixels, or `null` for a sharp image.
 * @param description What the image shows.
 */
@Composable
private fun RoundImage(
    url: String,
    blur: Float?,
    description: String,
) {
    val context = LocalContext.current
    val animates =
        remember(context) {
            Settings.Global.getFloat(
                context.contentResolver,
                Settings.Global.ANIMATOR_DURATION_SCALE,
                1f,
            ) !=
                0f
        }
    val canBlur = Build.VERSION.SDK_INT >= Build.VERSION_CODES.S
    val pixels = if (blur == null || canBlur) null else pixelSize(blur)
    val request =
        remember(url, animates, pixels) {
            val builder = ImageRequest.Builder(context).data(url)
            if (!animates) {
                builder.repeatCount(0)
            }
            if (pixels != null) {
                builder.size(pixels).memoryCacheKey(MemoryCache.Key("$url@$pixels"))
                // Shows the previous, blurrier step while this one loads.
                pixelSteps.getOrNull(pixelSteps.indexOf(pixels) - 1)?.let {
                    builder.placeholderMemoryCacheKey(MemoryCache.Key("$url@$it"))
                }
            }
            builder.build()
        }
    val inset = Modifier.fillMaxSize().padding(Metrics.tightSpacing)
    val blurred =
        if (blur != null && canBlur) {
            Modifier.blur(blur.dp, BlurredEdgeTreatment.Rectangle)
        } else {
            Modifier
        }
    AsyncImage(
        model = request,
        contentDescription = description,
        contentScale = ContentScale.Fit,
        filterQuality = if (pixels != null) FilterQuality.Low else FilterQuality.Medium,
        modifier = inset.then(blurred).testTag("guess.image"),
    )
}

/**
 * The image size that looks about as blurred as [blur] when scaled up, for systems before
 * Android 12, which cannot blur views.
 *
 * @param blur The blur radius.
 * @return The size in pixels.
 */
private fun pixelSize(blur: Float): Int {
    val wanted = (pixelSteps.first() * START_SCALE / blur.coerceAtLeast(1f)).roundToInt()
    return pixelSteps.lastOrNull { it <= wanted } ?: pixelSteps.first()
}

/** The blur at which the image shows at its smallest size. */
private const val START_SCALE = 28f
