package io.github.mrewyorg.botge.emotes

import androidx.activity.compose.BackHandler
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.saveable.rememberSaveable
import androidx.compose.runtime.setValue
import androidx.compose.ui.Modifier
import androidx.lifecycle.compose.collectAsStateWithLifecycle
import androidx.lifecycle.viewmodel.compose.viewModel
import androidx.lifecycle.viewmodel.initializer
import androidx.lifecycle.viewmodel.viewModelFactory
import io.github.mrewyorg.botge.app.AppSetup
import io.github.mrewyorg.botge.app.LaunchRequest
import io.github.mrewyorg.botge.app.LaunchRequests
import io.github.mrewyorg.botge.app.ServerStatus
import io.github.mrewyorg.botge.core.api.EmoteAction
import io.github.mrewyorg.botge.core.api.SharedGuild
import io.github.mrewyorg.botge.history.CatalogHistoryRoute

/**
 * Connects a server's emotes, and its catalog history for administrators, to their view models.
 *
 * @param setup The configured services.
 * @param guild The selected server.
 * @param onSignedOut Logs out when Discord no longer accepts the login.
 * @param launchRequests Shortcut requests; Search emotes focuses the search field.
 * @param status Announces catalog restores and tells whether the settings have unsaved changes.
 * @param modifier Modifier for the screen.
 * @param viewModel Loads the server's emotes and the 7TV rankings.
 */
@Composable
fun EmotesRoute(
    setup: AppSetup.Ready,
    guild: SharedGuild,
    onSignedOut: () -> Unit,
    launchRequests: LaunchRequests,
    status: ServerStatus,
    modifier: Modifier = Modifier,
    viewModel: EmotesViewModel =
        viewModel(
            key = "emotes-${guild.id}",
            factory =
                viewModelFactory {
                    initializer {
                        EmotesViewModel(setup.api, setup.discovery, guild.id, onSignedOut, status)
                    }
                },
        ),
) {
    var showsHistory by rememberSaveable(guild.id) { mutableStateOf(false) }
    var searchFocus by remember { mutableIntStateOf(0) }
    val request by launchRequests.latest.collectAsStateWithLifecycle()
    LaunchedEffect(request) {
        if (request == LaunchRequest.SearchEmotes) {
            launchRequests.handled()
            showsHistory = false
            viewModel.selectSource(EmotesSource.Server)
            searchFocus++
        }
    }
    if (showsHistory && guild.isAdministrator) {
        BackHandler { showsHistory = false }
        CatalogHistoryRoute(
            setup = setup,
            guildId = guild.id,
            status = status,
            onSignedOut = onSignedOut,
            onBack = { showsHistory = false },
            modifier = modifier,
        )
        return
    }
    val state by viewModel.uiState.collectAsStateWithLifecycle()
    EmotesScreen(
        guild = guild,
        state = state,
        actions =
            EmotesActions(
                onSelectSource = viewModel::selectSource,
                onFilterChange = viewModel::updateFilter,
                onRefresh = viewModel::refresh,
                onLoadMore = viewModel.pages::loadMore,
                onRetry = viewModel::retry,
                onAdd = { viewModel.change(it, EmoteAction.Add) },
                onRemove = { viewModel.change(it, EmoteAction.Remove) },
                onStartSelecting = { viewModel.setSelecting(true) },
                onStopSelecting = { viewModel.setSelecting(false) },
                onToggle = viewModel::toggleSelection,
                onApplySelection = viewModel::applySelection,
                onMessageShown = viewModel::messageShown,
                onOpenHistory = { showsHistory = true },
            ),
        modifier = modifier,
        searchFocus = searchFocus,
    )
}
