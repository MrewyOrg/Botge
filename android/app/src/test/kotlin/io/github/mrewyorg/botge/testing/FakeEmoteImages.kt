package io.github.mrewyorg.botge.testing

import android.graphics.Bitmap
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Paint
import android.graphics.RectF
import androidx.core.graphics.createBitmap
import coil3.ImageLoader
import coil3.PlatformContext
import coil3.SingletonImageLoader
import coil3.annotation.DelicateCoilApi
import coil3.asImage
import coil3.test.FakeImageLoaderEngine

/** Pixels per side of a fake emote image. */
private const val SIZE = 128

/**
 * Replaces Coil's image loader with one that draws a colored face per emote, without network.
 *
 * @param context The application context.
 * @param numbers The emote numbers whose images get their own color; others get the default.
 */
@OptIn(DelicateCoilApi::class)
fun installFakeEmoteImages(
    context: PlatformContext,
    numbers: Iterable<Int> = 0..400,
) {
    val builder = FakeImageLoaderEngine.Builder()
    for (number in numbers) {
        val id = sevenTvId(number)
        builder.intercept({ it is String && id in it }, face(number).asImage())
    }
    val engine = builder.default(face(0).asImage()).build()
    SingletonImageLoader.setUnsafe(ImageLoader.Builder(context).components { add(engine) }.build())
}

/** A round face whose color depends on [number]. */
private fun face(number: Int): Bitmap {
    val bitmap = createBitmap(SIZE, SIZE)
    val canvas = Canvas(bitmap)
    val paint = Paint(Paint.ANTI_ALIAS_FLAG)
    paint.color = Color.HSVToColor(floatArrayOf((number * 47 % 360).toFloat(), 0.55f, 0.95f))
    canvas.drawCircle(64f, 64f, 60f, paint)
    paint.color = Color.rgb(40, 32, 48)
    canvas.drawCircle(44f, 52f, 9f, paint)
    canvas.drawCircle(84f, 52f, 9f, paint)
    paint.style = Paint.Style.STROKE
    paint.strokeWidth = 8f
    paint.strokeCap = Paint.Cap.ROUND
    if (number % 3 == 0) {
        paint.style = Paint.Style.FILL
        canvas.drawCircle(64f, 86f, 12f, paint)
    } else {
        canvas.drawArc(RectF(38f, 56f, 90f, 98f), 20f, 140f, false, paint)
    }
    return bitmap
}
