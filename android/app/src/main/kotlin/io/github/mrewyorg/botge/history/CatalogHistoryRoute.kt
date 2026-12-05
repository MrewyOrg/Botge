package io.github.mrewyorg.botge.history

import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.ui.Modifier
import androidx.lifecycle.compose.collectAsStateWithLifecycle
import androidx.lifecycle.viewmodel.compose.viewModel
import androidx.lifecycle.viewmodel.initializer
import androidx.lifecycle.viewmodel.viewModelFactory
import io.github.mrewyorg.botge.app.AppSetup
import io.github.mrewyorg.botge.app.ServerStatus

/**
 * Connects a server's catalog history to its view model.
 *
 * @param setup The configured services.
 * @param guildId The Discord server ID.
 * @param status Tells whether the settings have unsaved changes, and hears about restores.
 * @param onSignedOut Logs out when Discord no longer accepts the login.
 * @param onBack Returns to the emotes.
 * @param modifier Modifier for the screen.
 * @param viewModel Loads and restores revisions.
 */
@Composable
fun CatalogHistoryRoute(
    setup: AppSetup.Ready,
    guildId: String,
    status: ServerStatus,
    onSignedOut: () -> Unit,
    onBack: () -> Unit,
    modifier: Modifier = Modifier,
    viewModel: CatalogHistoryViewModel =
        viewModel(
            key = "history-$guildId",
            factory =
                viewModelFactory {
                    initializer {
                        CatalogHistoryViewModel(setup.api, guildId, onSignedOut, status)
                    }
                },
        ),
) {
    val state by viewModel.uiState.collectAsStateWithLifecycle()
    CatalogHistoryScreen(
        state = state,
        onBack = onBack,
        onRefresh = viewModel::refresh,
        onPreview = viewModel::preview,
        onRestore = viewModel::restore,
        modifier = modifier,
    )
}
