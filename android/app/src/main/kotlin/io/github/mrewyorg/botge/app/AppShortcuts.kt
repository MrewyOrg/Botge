package io.github.mrewyorg.botge.app

import android.content.Context
import android.content.Intent
import androidx.core.content.pm.ShortcutInfoCompat
import androidx.core.content.pm.ShortcutManagerCompat
import androidx.core.graphics.drawable.IconCompat
import io.github.mrewyorg.botge.R

/**
 * Publishes the launcher shortcuts that match the iPhone app's Siri shortcuts: search emotes and
 * play Guess. They are dynamic so they follow the build's application ID.
 *
 * @param context The application context.
 */
fun publishAppShortcuts(context: Context) {
    val shortcuts =
        listOf(
            shortcut(
                context,
                LaunchRequest.SearchEmotes,
                R.string.emotes_search,
                R.drawable.ic_shortcut_search,
            ),
            shortcut(
                context,
                LaunchRequest.OpenGuess,
                R.string.shortcut_guess,
                R.drawable.ic_shortcut_guess,
            ),
        )
    ShortcutManagerCompat.setDynamicShortcuts(context, shortcuts)
}

private fun shortcut(
    context: Context,
    request: LaunchRequest,
    label: Int,
    icon: Int,
): ShortcutInfoCompat =
    ShortcutInfoCompat
        .Builder(context, request.name)
        .setRank(request.ordinal)
        .setShortLabel(context.getString(label))
        .setIcon(IconCompat.createWithResource(context, icon))
        .setIntent(Intent(context, MainActivity::class.java).setAction(request.action))
        .build()
