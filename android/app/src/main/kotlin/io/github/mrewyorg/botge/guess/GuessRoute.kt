package io.github.mrewyorg.botge.guess

import android.Manifest
import android.content.pm.PackageManager
import android.os.Build
import androidx.activity.compose.rememberLauncherForActivityResult
import androidx.activity.result.contract.ActivityResultContracts
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.SideEffect
import androidx.compose.runtime.getValue
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.LocalContext
import androidx.core.content.ContextCompat
import androidx.lifecycle.compose.collectAsStateWithLifecycle
import androidx.lifecycle.viewmodel.compose.viewModel
import androidx.lifecycle.viewmodel.initializer
import androidx.lifecycle.viewmodel.viewModelFactory
import io.github.mrewyorg.botge.app.AppSetup
import io.github.mrewyorg.botge.app.ServerStatus
import io.github.mrewyorg.botge.core.api.SharedGuild

/**
 * Connects a server's Guess room to its view model; a match keeps going on other destinations.
 *
 * @param setup The configured services.
 * @param guild The selected server.
 * @param notifier Shows a match in an ongoing notification.
 * @param onSignedOut Logs out when Discord no longer accepts the login.
 * @param status Learns whether a match is running.
 * @param modifier Modifier for the screen.
 * @param viewModel Plays in the room.
 */
@Composable
fun GuessRoute(
    setup: AppSetup.Ready,
    guild: SharedGuild,
    notifier: GuessNotifier,
    onSignedOut: () -> Unit,
    status: ServerStatus,
    modifier: Modifier = Modifier,
    viewModel: GuessViewModel =
        viewModel(
            key = "guess-${guild.id}",
            factory =
                viewModelFactory {
                    initializer {
                        GuessViewModel(setup.game, guild, notifier, onSignedOut, status)
                    }
                },
        ),
) {
    val state by viewModel.uiState.collectAsStateWithLifecycle()
    LaunchedEffect(guild) { viewModel.updateGuild(guild) }
    NotificationPermission(
        isAsking = state.asksNotificationPermission,
        onAsk = viewModel::notificationPermissionAsked,
    )
    val room = state.room
    if (room == null) {
        GuessStartScreen(guild, onOpen = viewModel::open, modifier = modifier)
    } else {
        GuessRoomScreen(
            guild = guild,
            room = room,
            state = state,
            actions =
                GuessActions(
                    onOpen = viewModel::open,
                    onLeave = viewModel::leave,
                    onRetry = viewModel::retry,
                    onStart = viewModel::start,
                    onGuessChange = viewModel::updateGuess,
                    onSubmit = viewModel::submitGuess,
                    onWrongGuessShown = viewModel::wrongGuessShown,
                ),
            modifier = modifier,
        )
    }
}

/**
 * Asks for permission to show the match notification when a room opens, on Android 13 and later.
 * The view model remembers that it asked, so rotating or returning to the tab does not ask again.
 * Declining changes nothing else.
 *
 * @param isAsking Whether a newly opened room still needs the question.
 * @param onAsk Records that the question is being handled, so it is asked once.
 */
@Composable
private fun NotificationPermission(
    isAsking: Boolean,
    onAsk: () -> Unit,
) {
    val context = LocalContext.current
    val launcher = rememberLauncherForActivityResult(ActivityResultContracts.RequestPermission()) {}
    if (isAsking) {
        SideEffect {
            onAsk()
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.TIRAMISU) {
                val permission = Manifest.permission.POST_NOTIFICATIONS
                if (ContextCompat.checkSelfPermission(context, permission) !=
                    PackageManager.PERMISSION_GRANTED
                ) {
                    launcher.launch(permission)
                }
            }
        }
    }
}
