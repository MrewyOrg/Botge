package io.github.mrewyorg.botge.guess

import android.Manifest
import android.content.pm.PackageManager
import android.os.Build
import androidx.activity.compose.rememberLauncherForActivityResult
import androidx.activity.result.contract.ActivityResultContracts
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.LocalContext
import androidx.core.content.ContextCompat
import androidx.lifecycle.compose.collectAsStateWithLifecycle
import androidx.lifecycle.viewmodel.compose.viewModel
import androidx.lifecycle.viewmodel.initializer
import androidx.lifecycle.viewmodel.viewModelFactory
import io.github.mrewyorg.botge.app.AppSetup
import io.github.mrewyorg.botge.core.api.SharedGuild

/**
 * Connects a server's Guess room to its view model; a match keeps going on other destinations.
 *
 * @param setup The configured services.
 * @param guild The selected server.
 * @param notifier Shows a match in an ongoing notification.
 * @param onSignedOut Logs out when Discord no longer accepts the login.
 * @param modifier Modifier for the screen.
 * @param viewModel Plays in the room.
 */
@Composable
fun GuessRoute(
    setup: AppSetup.Ready,
    guild: SharedGuild,
    notifier: GuessNotifier,
    onSignedOut: () -> Unit,
    modifier: Modifier = Modifier,
    viewModel: GuessViewModel =
        viewModel(
            key = "guess-${guild.id}",
            factory =
                viewModelFactory {
                    initializer {
                        GuessViewModel(setup.game, guild, notifier, onSignedOut)
                    }
                },
        ),
) {
    val state by viewModel.uiState.collectAsStateWithLifecycle()
    val room = state.room
    NotificationPermission(isInRoom = room != null)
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
                ),
            modifier = modifier,
        )
    }
}

/**
 * Asks once per room for permission to show the match notification, on Android 13 and later.
 * Declining changes nothing else.
 *
 * @param isInRoom Whether a room is open.
 */
@Composable
private fun NotificationPermission(isInRoom: Boolean) {
    val context = LocalContext.current
    val launcher = rememberLauncherForActivityResult(ActivityResultContracts.RequestPermission()) {}
    LaunchedEffect(isInRoom) {
        if (isInRoom && Build.VERSION.SDK_INT >= Build.VERSION_CODES.TIRAMISU) {
            val permission = Manifest.permission.POST_NOTIFICATIONS
            if (ContextCompat.checkSelfPermission(context, permission) !=
                PackageManager.PERMISSION_GRANTED
            ) {
                launcher.launch(permission)
            }
        }
    }
}
