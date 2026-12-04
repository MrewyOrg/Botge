package io.github.mrewyorg.botge.history

import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.ui.Modifier
import androidx.lifecycle.compose.collectAsStateWithLifecycle
import androidx.lifecycle.viewmodel.compose.viewModel
import androidx.lifecycle.viewmodel.initializer
import androidx.lifecycle.viewmodel.viewModelFactory
import io.github.mrewyorg.botge.app.AppSetup

/**
 * Connects a server's catalog history to its view model.
 *
 * @param setup The configured services.
 * @param guildId The Discord server ID.
 * @param onCatalogChange Reloads the catalog after a restore.
 * @param onSignedOut Logs out when Discord no longer accepts the login.
 * @param onBack Returns to the emotes.
 * @param modifier Modifier for the screen.
 * @param viewModel Loads and restores revisions.
 */
@Composable
fun CatalogHistoryRoute(
    setup: AppSetup.Ready,
    guildId: String,
    onCatalogChange: () -> Unit,
    onSignedOut: () -> Unit,
    onBack: () -> Unit,
    modifier: Modifier = Modifier,
    viewModel: CatalogHistoryViewModel =
        viewModel(
            key = "history-$guildId",
            factory =
                viewModelFactory {
                    initializer {
                        CatalogHistoryViewModel(setup.api, guildId, onCatalogChange, onSignedOut)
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
