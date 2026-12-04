package io.github.mrewyorg.botge.ui

import android.os.Build
import androidx.compose.foundation.isSystemInDarkTheme
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.darkColorScheme
import androidx.compose.material3.dynamicDarkColorScheme
import androidx.compose.material3.dynamicLightColorScheme
import androidx.compose.material3.lightColorScheme
import androidx.compose.runtime.Composable
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.platform.LocalContext

/** The near-black of Botge's logo, used when the device offers no dynamic color. */
private val BotgeInk = Color(0xFF1B1B1F)

/** The logo's white, softened for dark backgrounds. */
private val BotgePaper = Color(0xFFE4E1E6)

/**
 * Material 3 theme following the system appearance, with the wallpaper's dynamic color on
 * Android 12 and later, as Material guidance recommends.
 *
 * @param darkTheme Whether to use dark colors; defaults to the system setting.
 * @param dynamicColor Whether to use wallpaper colors where available.
 * @param content The themed content.
 */
@Composable
fun BotgeTheme(
    darkTheme: Boolean = isSystemInDarkTheme(),
    dynamicColor: Boolean = true,
    content: @Composable () -> Unit,
) {
    val context = LocalContext.current
    val colors =
        when {
            dynamicColor && Build.VERSION.SDK_INT >= Build.VERSION_CODES.S -> {
                if (darkTheme) dynamicDarkColorScheme(context) else dynamicLightColorScheme(context)
            }

            darkTheme -> {
                darkColorScheme(primary = BotgePaper)
            }

            else -> {
                lightColorScheme(primary = BotgeInk)
            }
        }
    MaterialTheme(colorScheme = colors, content = content)
}
