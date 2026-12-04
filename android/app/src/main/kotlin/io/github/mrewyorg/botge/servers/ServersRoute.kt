package io.github.mrewyorg.botge.servers

import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.ui.Modifier
import androidx.lifecycle.compose.collectAsStateWithLifecycle
import androidx.lifecycle.viewmodel.compose.viewModel
import androidx.lifecycle.viewmodel.initializer
import androidx.lifecycle.viewmodel.viewModelFactory
import io.github.mrewyorg.botge.app.AppContainer
import io.github.mrewyorg.botge.app.AppSetup

/**
 * Connects the server list to its view model.
 *
 * @param setup The configured services.
 * @param container The app's services.
 * @param modifier Modifier for the screen.
 * @param viewModel Loads and selects servers.
 */
@Composable
fun ServersRoute(
    setup: AppSetup.Ready,
    container: AppContainer,
    modifier: Modifier = Modifier,
    viewModel: ServersViewModel =
        viewModel(
            factory =
                viewModelFactory {
                    initializer {
                        ServersViewModel(setup.api, setup.session, container.serverSelection)
                    }
                },
        ),
) {
    val state by viewModel.uiState.collectAsStateWithLifecycle()
    ServersScreen(
        state = state,
        onRefresh = viewModel::refresh,
        onSelect = viewModel::select,
        onSignOut = viewModel::signOut,
        modifier = modifier,
    )
}
