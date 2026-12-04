package io.github.mrewyorg.botge.app

import androidx.compose.material3.CircularProgressIndicator
import androidx.compose.material3.FilledTonalButton
import androidx.compose.material3.Icon
import androidx.compose.material3.Text
import androidx.compose.material3.adaptive.navigationsuite.NavigationSuiteItem
import androidx.compose.material3.adaptive.navigationsuite.NavigationSuiteScaffold
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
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
import io.github.mrewyorg.botge.emotes.EmotesRoute
import io.github.mrewyorg.botge.servers.ServersScreen
import io.github.mrewyorg.botge.servers.ServersUiState
import io.github.mrewyorg.botge.servers.ServersViewModel
import io.github.mrewyorg.botge.ui.Placeholder

/**
 * The signed-in app: emotes and servers, with a navigation bar on phones and a rail on wider
 * screens.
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
            Destination.Emotes -> {
                SelectedEmotes(
                    setup = setup,
                    state = serversState,
                    onSignedOut = servers::signOut,
                    onShowServers = { destination = Destination.Servers },
                )
            }

            Destination.Servers -> {
                ServersScreen(
                    state = serversState,
                    onRefresh = servers::refresh,
                    onSelect = { id ->
                        servers.select(id)
                        destination = Destination.Emotes
                    },
                    onSignOut = servers::signOut,
                )
            }
        }
    }
}

@Composable
private fun SelectedEmotes(
    setup: AppSetup.Ready,
    state: ServersUiState,
    onSignedOut: () -> Unit,
    onShowServers: () -> Unit,
    modifier: Modifier = Modifier,
) {
    val guild = state.guilds.firstOrNull { it.id == state.selectedId }
    when {
        guild != null -> {
            EmotesRoute(setup, guild, onSignedOut = onSignedOut, modifier = modifier)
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
            Destination.Servers -> R.drawable.ic_dns
        }

private val Destination.label: Int
    get() =
        when (this) {
            Destination.Emotes -> R.string.nav_emotes
            Destination.Servers -> R.string.servers_title
        }
