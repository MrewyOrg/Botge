package io.github.mrewyorg.botge.guess

import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.ui.Modifier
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
 * @param onSignedOut Logs out when Discord no longer accepts the login.
 * @param modifier Modifier for the screen.
 * @param viewModel Plays in the room.
 */
@Composable
fun GuessRoute(
    setup: AppSetup.Ready,
    guild: SharedGuild,
    onSignedOut: () -> Unit,
    modifier: Modifier = Modifier,
    viewModel: GuessViewModel =
        viewModel(
            key = "guess-${guild.id}",
            factory =
                viewModelFactory {
                    initializer {
                        GuessViewModel(
                            setup.game,
                            guild.id,
                            onSignedOut,
                        )
                    }
                },
        ),
) {
    val state by viewModel.uiState.collectAsStateWithLifecycle()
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
                ),
            modifier = modifier,
        )
    }
}
