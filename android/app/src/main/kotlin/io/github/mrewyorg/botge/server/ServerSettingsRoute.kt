package io.github.mrewyorg.botge.server

import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.ui.Modifier
import androidx.lifecycle.compose.collectAsStateWithLifecycle
import androidx.lifecycle.viewmodel.compose.viewModel
import androidx.lifecycle.viewmodel.initializer
import androidx.lifecycle.viewmodel.viewModelFactory
import io.github.mrewyorg.botge.app.AppSetup
import io.github.mrewyorg.botge.app.ServerStatus
import io.github.mrewyorg.botge.core.api.SharedGuild

/**
 * Connects a server's settings to their view model; drafts survive switching destinations.
 *
 * @param setup The configured services.
 * @param guild The selected server.
 * @param onSignedOut Logs out when Discord no longer accepts the login.
 * @param status Learns about unsaved changes and announces catalog restores.
 * @param modifier Modifier for the screen.
 * @param viewModel Loads and saves the settings.
 */
@Composable
fun ServerSettingsRoute(
    setup: AppSetup.Ready,
    guild: SharedGuild,
    onSignedOut: () -> Unit,
    status: ServerStatus,
    modifier: Modifier = Modifier,
    viewModel: ServerSettingsViewModel =
        viewModel(
            key = "server-${guild.id}",
            factory =
                viewModelFactory {
                    initializer { ServerSettingsViewModel(setup.api, guild, onSignedOut, status) }
                },
        ),
) {
    val state by viewModel.uiState.collectAsStateWithLifecycle()
    LaunchedEffect(guild) { viewModel.updateGuild(guild) }
    ServerSettingsScreen(
        guild = guild,
        state = state,
        actions =
            ServerSettingsActions(
                onRefresh = viewModel::load,
                onSave = viewModel::save,
                onDiscard = viewModel::discardChanges,
                onVoiceChange = { voice -> viewModel.editDrafts { it.copy(voice = voice) } },
                onPolicyChange = { policy -> viewModel.editDrafts { it.copy(policy = policy) } },
                onToggleRole = viewModel::toggleRole,
                onBorderEnabledChange = { on ->
                    viewModel.editDrafts { it.copy(isBorderEnabled = on) }
                },
                onBorderPick = { color -> viewModel.editDrafts { it.copy(borderPick = color) } },
                onMessageShown = viewModel::messageShown,
            ),
        modifier = modifier,
    )
}
