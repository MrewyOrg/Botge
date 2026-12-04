package io.github.mrewyorg.botge.app

import androidx.compose.material3.CircularProgressIndicator
import androidx.compose.material3.FilledTonalButton
import androidx.compose.material3.Icon
import androidx.compose.material3.Text
import androidx.compose.material3.adaptive.navigationsuite.NavigationSuiteItem
import androidx.compose.material3.adaptive.navigationsuite.NavigationSuiteScaffold
import androidx.compose.runtime.Composable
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
import io.github.mrewyorg.botge.ui.Placeholder

/**
 * The signed-in app: emotes, Guess, server settings and the server list, with a navigation bar
 * on phones and a rail on wider screens.
 *
 * @param setup The configured services.
 * @param container The app's services.
 * @param modifier Modifier for the scaffold.
 * @param servers Loads and selects servers; shared by both destinations.
 */
@Composable
fun SignedInRoute(
    setup: AppSetup.Ready,
    container: AppContainer,
    modifier: Modifier = Modifier,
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
    var isShowingAbout by rememberSaveable { mutableStateOf(false) }
    LaunchRequestHandler(container.launchRequests) { destination = it }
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
        when (destination) {
            Destination.Emotes, Destination.Guess, Destination.Server -> {
                SelectedServer(
                    state = serversState,
                    onShowServers = { destination = Destination.Servers },
                ) { guild ->
                    ServerDestination(destination, setup, container, guild, servers::signOut)
                }
            }

            Destination.Servers -> {
                if (isShowingAbout) {
                    AboutRoute(onClose = { isShowingAbout = false })
                } else {
                    ServersScreen(
                        state = serversState,
                        onRefresh = servers::refresh,
                        onSelect = { id ->
                            servers.select(id)
                            destination = Destination.Emotes
                        },
                        onSignOut = servers::signOut,
                        onShowAbout = { isShowingAbout = true },
                    )
                }
            }
        }
    }
}

/**
 * Opens the destination a shortcut or notification asked for.
 *
 * @param requests Requests that reached the app.
 * @param onOpen Shows a destination.
 */
@Composable
private fun LaunchRequestHandler(
    requests: LaunchRequests,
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

            // The Emotes destination focuses its search field and marks the request handled.
            LaunchRequest.SearchEmotes -> {
                open(Destination.Emotes)
            }

            null -> {}
        }
    }
}

/**
 * One of the selected server's destinations.
 *
 * @param destination Emotes, Guess or Server.
 * @param setup The configured services.
 * @param container The app's services.
 * @param guild The selected server.
 * @param onSignedOut Logs out when Discord no longer accepts the login.
 */
@Composable
private fun ServerDestination(
    destination: Destination,
    setup: AppSetup.Ready,
    container: AppContainer,
    guild: SharedGuild,
    onSignedOut: () -> Unit,
) {
    when (destination) {
        Destination.Guess -> GuessRoute(setup, guild, container.guessNotifier, onSignedOut)
        Destination.Server -> ServerSettingsRoute(setup, guild, onSignedOut)
        else -> EmotesRoute(setup, guild, onSignedOut, container.launchRequests)
    }
}

/**
 * Shows [content] for the selected server, or asks the member to choose one.
 *
 * @param state The servers and the selection.
 * @param onShowServers Opens the server list.
 * @param modifier Modifier for the placeholders.
 * @param content The destination for the selected server.
 */
@Composable
private fun SelectedServer(
    state: ServersUiState,
    onShowServers: () -> Unit,
    modifier: Modifier = Modifier,
    content: @Composable (SharedGuild) -> Unit,
) {
    val guild = state.guilds.firstOrNull { it.id == state.selectedId }
    when {
        guild != null -> {
            content(guild)
        }

        state.selectedId != null && !state.hasLoaded && state.failure == null -> {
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
