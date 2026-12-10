package io.github.mrewyorg.botge.app

import androidx.compose.material3.CircularProgressIndicator
import androidx.compose.material3.FilledTonalButton
import androidx.compose.material3.Icon
import androidx.compose.material3.Text
import androidx.compose.material3.adaptive.navigationsuite.NavigationSuiteItem
import androidx.compose.material3.adaptive.navigationsuite.NavigationSuiteScaffold
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.rememberUpdatedState
import androidx.compose.runtime.saveable.rememberSaveable
import androidx.compose.runtime.setValue
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.painterResource
import androidx.compose.ui.res.stringResource
import androidx.lifecycle.compose.collectAsStateWithLifecycle
import androidx.lifecycle.viewmodel.compose.LocalViewModelStoreOwner
import androidx.lifecycle.viewmodel.compose.viewModel
import androidx.lifecycle.viewmodel.initializer
import androidx.lifecycle.viewmodel.viewModelFactory
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.about.AboutRoute
import io.github.mrewyorg.botge.core.api.SharedGuild
import io.github.mrewyorg.botge.emotes.EmotesRoute
import io.github.mrewyorg.botge.guess.GuessRoute
import io.github.mrewyorg.botge.server.ServerSettingsRoute
import io.github.mrewyorg.botge.servers.ServersScreen
import io.github.mrewyorg.botge.servers.ServersUiState
import io.github.mrewyorg.botge.servers.ServersViewModel
import io.github.mrewyorg.botge.servers.SignOutFailedDialog
import io.github.mrewyorg.botge.servers.SwitchServerDialog
import io.github.mrewyorg.botge.ui.Placeholder

/**
 * The signed-in app: emotes, Guess, server settings and the server list, with a navigation bar
 * on phones and a rail on wider screens.
 *
 * Each server's destinations keep their view models in the server's scope, which ends when the
 * member switches to another server; switching first asks when that would leave a Guess match or
 * discard unsaved settings.
 *
 * @param setup The configured services.
 * @param container The app's services.
 * @param modifier Modifier for the scaffold.
 * @param scopes Owns the signed-in view models.
 * @param servers Loads and selects servers; shared by both destinations.
 */
@Composable
fun SignedInRoute(
    setup: AppSetup.Ready,
    container: AppContainer,
    modifier: Modifier = Modifier,
    scopes: SignedInScopes = viewModel(),
    servers: ServersViewModel =
        viewModel(
            factory =
                viewModelFactory {
                    initializer {
                        ServersViewModel(setup.api, setup.session, container.serverSelection)
                    }
                },
        ),
) {
    val serversState by servers.uiState.collectAsStateWithLifecycle()
    var destination by rememberSaveable {
        val hasSelection = serversState.selectedId != null
        mutableStateOf(if (hasSelection) Destination.Emotes else Destination.Servers)
    }
    var pendingSwitch by rememberSaveable { mutableStateOf<String?>(null) }
    val selectedId = serversState.selectedId
    // Ends the previous server's scope: its match, its drafts and its notification.
    LaunchedEffect(selectedId) { scopes.keepOnly(selectedId) }
    LaunchRequestHandler(container.launchRequests, serversState.isMissingSelection) {
        destination = it
    }
    val select = { id: String ->
        servers.select(id)
        destination = Destination.Emotes
    }
    val showServers = { destination = Destination.Servers }
    NavigationSuiteScaffold(
        modifier = modifier,
        navigationItems = {
            Destination.entries.forEach { item ->
                NavigationSuiteItem(
                    selected = destination == item,
                    onClick = { destination = item },
                    icon = { Icon(painterResource(item.icon), contentDescription = null) },
                    label = { Text(stringResource(item.label)) },
                    modifier = Modifier.testTag("nav.$item"),
                )
            }
        },
    ) {
        if (destination == Destination.Servers) {
            ServersDestination(
                state = serversState,
                onRefresh = servers::refresh,
                onSignOut = servers::signOut,
                onSelect = { id ->
                    val current = selectedId?.let(scopes::server)?.status
                    if (id != selectedId && current?.needsSwitchConfirmation == true) {
                        pendingSwitch = id
                    } else {
                        select(id)
                    }
                },
            )
        } else {
            SelectedServer(serversState, scopes, showServers) { guild, scope ->
                ServerDestination(destination, setup, container, guild, scope, servers::signOut)
            }
        }
    }
    SignOutFailure(serversState.signOutFailed, servers::dismissSignOutFailure)
    pendingSwitch?.let { switchTo ->
        SwitchConfirmation(serversState, scopes, onDismiss = { pendingSwitch = null }) {
            pendingSwitch = null
            select(switchTo)
        }
    }
}

/**
 * The server list, or About & legal opened from its menu.
 *
 * @param state The servers and the selection.
 * @param onRefresh Reloads the servers.
 * @param onSignOut Logs out.
 * @param onSelect Selects a server, asking first when that would lose something.
 */
@Composable
private fun ServersDestination(
    state: ServersUiState,
    onRefresh: () -> Unit,
    onSignOut: () -> Unit,
    onSelect: (String) -> Unit,
) {
    var isShowingAbout by rememberSaveable { mutableStateOf(false) }
    if (isShowingAbout) {
        AboutRoute(onClose = { isShowingAbout = false })
    } else {
        ServersScreen(
            state = state,
            onRefresh = onRefresh,
            onSelect = onSelect,
            onSignOut = onSignOut,
            onShowAbout = { isShowingAbout = true },
        )
    }
}

/**
 * One of the selected server's destinations.
 *
 * @param destination Emotes, Guess or Server.
 * @param setup The configured services.
 * @param container The app's services.
 * @param guild The selected server.
 * @param scope The server's scope.
 * @param onSignedOut Logs out when Discord no longer accepts the login.
 */
@Composable
private fun ServerDestination(
    destination: Destination,
    setup: AppSetup.Ready,
    container: AppContainer,
    guild: SharedGuild,
    scope: ServerScope,
    onSignedOut: () -> Unit,
) {
    when (destination) {
        Destination.Guess -> {
            GuessRoute(setup, guild, container.guessNotifier, onSignedOut, scope.status)
        }

        Destination.Server -> {
            ServerSettingsRoute(setup, guild, onSignedOut, scope.status)
        }

        Destination.Emotes, Destination.Servers -> {
            EmotesRoute(setup, guild, onSignedOut, container.launchRequests, scope.status)
        }
    }
}

/**
 * Asks before switching away from the selected server, when that would lose something.
 *
 * @param state The servers and the selection.
 * @param scopes Owns each server's state.
 * @param onDismiss Keeps the current server.
 * @param onSwitch Switches servers.
 */
@Composable
private fun SwitchConfirmation(
    state: ServersUiState,
    scopes: SignedInScopes,
    onDismiss: () -> Unit,
    onSwitch: () -> Unit,
) {
    val selectedId = state.selectedId ?: return
    val status = scopes.server(selectedId).status
    val isPlayingGuess by status.isPlayingGuess.collectAsStateWithLifecycle()
    SwitchServerDialog(
        serverName =
            state.guilds
                .firstOrNull { it.id == selectedId }
                ?.name
                .orEmpty(),
        isPlayingGuess = isPlayingGuess,
        onSwitch = onSwitch,
        onDismiss = onDismiss,
    )
}

/** Whether leaving the server would end a Guess match or discard unsaved settings. */
private val ServerStatus.needsSwitchConfirmation: Boolean
    get() = isPlayingGuess.value || hasUnsavedSettings.value

/**
 * Whether no selected server can be shown: none is selected, or the list loaded or failed without
 * it. While the list is still loading, the selected server may yet appear.
 */
private val ServersUiState.isMissingSelection: Boolean
    get() =
        guilds.none { it.id == selectedId } &&
            (selectedId == null || hasLoaded || failure != null)

/**
 * Opens the destination a shortcut or notification asked for.
 *
 * Search emotes is marked handled by the Emotes destination, which focuses its search field; when
 * no server can be shown, it is dropped instead, so it does not fire later when a server is picked.
 *
 * @param requests Requests that reached the app.
 * @param isMissingSelection Whether no selected server can be shown.
 * @param onOpen Shows a destination.
 */
@Composable
private fun LaunchRequestHandler(
    requests: LaunchRequests,
    isMissingSelection: Boolean,
    onOpen: (Destination) -> Unit,
) {
    val request by requests.latest.collectAsStateWithLifecycle()
    val open by rememberUpdatedState(onOpen)
    LaunchedEffect(request) {
        when (request) {
            LaunchRequest.OpenGuess -> {
                requests.handled()
                open(Destination.Guess)
            }

            LaunchRequest.SearchEmotes -> {
                open(Destination.Emotes)
            }

            null -> {}
        }
    }
    LaunchedEffect(request, isMissingSelection) {
        if (request == LaunchRequest.SearchEmotes && isMissingSelection) {
            requests.handled()
        }
    }
}

/**
 * Shows [content] for the selected server in its scope, or asks the member to choose one.
 *
 * @param state The servers and the selection.
 * @param scopes Owns each server's view models.
 * @param onShowServers Opens the server list.
 * @param modifier Modifier for the placeholders.
 * @param content The destination for the selected server and its scope.
 */
@Composable
private fun SelectedServer(
    state: ServersUiState,
    scopes: SignedInScopes,
    onShowServers: () -> Unit,
    modifier: Modifier = Modifier,
    content: @Composable (SharedGuild, ServerScope) -> Unit,
) {
    val guild = state.guilds.firstOrNull { it.id == state.selectedId }
    when {
        guild != null -> {
            val scope = scopes.server(guild.id)
            CompositionLocalProvider(LocalViewModelStoreOwner provides scope) {
                content(guild, scope)
            }
        }

        !state.isMissingSelection -> {
            Placeholder(title = stringResource(R.string.emotes_loading), modifier = modifier) {
                CircularProgressIndicator()
            }
        }

        else -> {
            Placeholder(
                title = stringResource(R.string.emotes_choose_server_title),
                detail = stringResource(R.string.emotes_choose_server_detail),
                modifier = modifier,
            ) {
                FilledTonalButton(
                    onClick = onShowServers,
                    modifier = Modifier.testTag("emotes.showServers"),
                ) {
                    Text(stringResource(R.string.emotes_show_servers))
                }
            }
        }
    }
}

private val Destination.icon: Int
    get() =
        when (this) {
            Destination.Emotes -> R.drawable.ic_mood
            Destination.Guess -> R.drawable.ic_videogame_asset
            Destination.Server -> R.drawable.ic_settings
            Destination.Servers -> R.drawable.ic_dns
        }

private val Destination.label: Int
    get() =
        when (this) {
            Destination.Emotes -> R.string.nav_emotes
            Destination.Guess -> R.string.nav_guess
            Destination.Server -> R.string.server
            Destination.Servers -> R.string.servers_title
        }

/** Shows [SignOutFailedDialog] while [failed] is true. */
@Composable
private fun SignOutFailure(
    failed: Boolean,
    onDismiss: () -> Unit,
) {
    if (failed) {
        SignOutFailedDialog(onDismiss = onDismiss)
    }
}
