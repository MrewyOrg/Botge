package io.github.mrewyorg.botge.guess

import android.Manifest
import android.app.PendingIntent
import android.content.Context
import android.content.Intent
import android.content.pm.PackageManager
import android.os.Build
import androidx.core.app.NotificationChannelCompat
import androidx.core.app.NotificationCompat
import androidx.core.app.NotificationManagerCompat
import androidx.core.content.ContextCompat
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.app.LaunchRequest
import io.github.mrewyorg.botge.app.MainActivity
import io.github.mrewyorg.botge.core.api.SharedGuild
import io.github.mrewyorg.botge.core.game.MatchProgress

/** The channel for matches in progress. */
private const val CHANNEL = "guess_match"

/** Notification ID; each server's match is told apart by its tag. */
private const val NOTIFICATION_ID = 1

/** How long a notification outlives its last update, so one left by a stopped app goes away. */
private const val STALE_MILLIS = 120_000L

/**
 * Shows a match as an ongoing notification that Android 16 and later can promote to a Live
 * Update, with a countdown in the status bar. On a locked screen it shows only the round and
 * countdown unless the user allows sensitive content there, as the iPhone app does under App Lock.
 *
 * @param context The application context.
 * @param clock The wall clock, in milliseconds.
 */
class SystemGuessNotifier(
    private val context: Context,
    private val clock: () -> Long = System::currentTimeMillis,
) : GuessNotifier {
    private val manager = NotificationManagerCompat.from(context)

    /** Whether the channel exists; it is created with the first notification, not each update. */
    private var hasChannel = false

    override fun show(
        guild: SharedGuild,
        progress: MatchProgress,
    ) {
        if (!canNotify()) {
            return
        }
        if (!hasChannel) {
            createChannel()
            hasChannel = true
        }
        val round = context.getString(R.string.guess_round, progress.round, progress.rounds)
        val public =
            builder(progress)
                .setContentTitle(context.getString(R.string.guess_notification_title))
                .setContentText(round)
                .build()
        val notification =
            builder(progress)
                .setContentTitle(context.getString(R.string.guess_notification_server, guild.name))
                .setContentText(detail(round, progress))
                .setVisibility(NotificationCompat.VISIBILITY_PRIVATE)
                .setPublicVersion(public)
                .build()
        try {
            manager.notify(guild.id, NOTIFICATION_ID, notification)
        } catch (_: SecurityException) {
            // The permission was revoked after the check; the match goes on without it.
        }
    }

    override fun cancel(guildId: String) {
        manager.cancel(guildId, NOTIFICATION_ID)
    }

    private fun canNotify(): Boolean {
        val isGranted =
            Build.VERSION.SDK_INT < Build.VERSION_CODES.TIRAMISU ||
                ContextCompat.checkSelfPermission(
                    context,
                    Manifest.permission.POST_NOTIFICATIONS,
                ) ==
                PackageManager.PERMISSION_GRANTED
        return isGranted && manager.areNotificationsEnabled()
    }

    private fun createChannel() {
        manager.createNotificationChannel(
            NotificationChannelCompat
                .Builder(CHANNEL, NotificationManagerCompat.IMPORTANCE_LOW)
                .setName(context.getString(R.string.guess_notification_channel))
                .setDescription(context.getString(R.string.guess_notification_channel_detail))
                .build(),
        )
    }

    private fun builder(progress: MatchProgress): NotificationCompat.Builder {
        val remaining = progress.remainingMillis?.toLong()
        val open =
            PendingIntent.getActivity(
                context,
                0,
                Intent(context, MainActivity::class.java).setAction(LaunchRequest.OpenGuess.action),
                PendingIntent.FLAG_IMMUTABLE or PendingIntent.FLAG_UPDATE_CURRENT,
            )
        return NotificationCompat
            .Builder(context, CHANNEL)
            .setSmallIcon(R.drawable.ic_videogame_asset)
            .setCategory(NotificationCompat.CATEGORY_PROGRESS)
            .setOngoing(true)
            .setOnlyAlertOnce(true)
            .setRequestPromotedOngoing(true)
            .setContentIntent(open)
            .setShortCriticalText("${progress.round}/${progress.rounds}")
            .setTimeoutAfter((remaining ?: 0L) + STALE_MILLIS)
            .apply {
                if (remaining != null) {
                    setWhen(clock() + remaining)
                    setShowWhen(true)
                    setUsesChronometer(true)
                    setChronometerCountDown(true)
                } else {
                    setShowWhen(false)
                }
            }
    }

    private fun detail(
        round: String,
        progress: MatchProgress,
    ): String {
        val score = progress.score
        val rank = progress.rank
        return if (score == null || rank == null) {
            round
        } else {
            val points =
                context.resources.getQuantityString(
                    R.plurals.guess_notification_points,
                    score,
                    score,
                )
            context.getString(
                R.string.guess_notification_detail,
                round,
                points,
                rank,
                progress.players,
            )
        }
    }
}
