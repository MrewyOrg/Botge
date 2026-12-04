package io.github.mrewyorg.botge.servers

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.widthIn
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.items
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.verticalScroll
import androidx.compose.material3.AlertDialog
import androidx.compose.material3.CircularProgressIndicator
import androidx.compose.material3.DropdownMenu
import androidx.compose.material3.DropdownMenuItem
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.FilledTonalButton
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Scaffold
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.material3.TopAppBar
import androidx.compose.material3.pulltorefresh.PullToRefreshBox
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.saveable.rememberSaveable
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.painterResource
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.text.style.TextAlign
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.ui.Metrics

/**
 * The servers the user shares with Botge, with pull to refresh and logout.
 *
 * @param state What to show.
 * @param onRefresh Reloads the servers.
 * @param onSelect Selects a server by ID.
 * @param onSignOut Logs out after the user confirms.
 * @param modifier Modifier for the screen.
 */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun ServersScreen(
    state: ServersUiState,
    onRefresh: () -> Unit,
    onSelect: (String) -> Unit,
    onSignOut: () -> Unit,
    modifier: Modifier = Modifier,
) {
    Scaffold(
        modifier = modifier,
        topBar = {
            TopAppBar(
                title = { Text(stringResource(R.string.servers_title)) },
                actions = { AccountMenu(onSignOut) },
            )
        },
    ) { padding ->
        PullToRefreshBox(
            isRefreshing = state.isRefreshing && state.hasLoaded,
            onRefresh = onRefresh,
            modifier = Modifier.padding(padding).fillMaxSize(),
            contentAlignment = Alignment.TopCenter,
        ) {
            ServersContent(
                state = state,
                onRefresh = onRefresh,
                onSelect = onSelect,
                modifier = Modifier.widthIn(max = Metrics.readableWidth).fillMaxSize(),
            )
        }
    }
}

@Composable
private fun ServersContent(
    state: ServersUiState,
    onRefresh: () -> Unit,
    onSelect: (String) -> Unit,
    modifier: Modifier = Modifier,
) {
    val failure = state.failure
    when {
        state.guilds.isNotEmpty() -> {
            LazyColumn(modifier.testTag("servers.list")) {
                items(state.guilds, key = { it.id }) { guild ->
                    ServerRow(
                        guild = guild,
                        isSelected = guild.id == state.selectedId,
                        onSelect = { onSelect(guild.id) },
                    )
                }
            }
        }

        state.hasLoaded -> {
            Placeholder(
                title = stringResource(R.string.servers_empty_title),
                detail = stringResource(R.string.servers_empty_detail),
                modifier = modifier,
            )
        }

        failure != null -> {
            Placeholder(
                title = stringResource(R.string.servers_unavailable),
                detail = failure.userMessage,
                modifier = modifier,
            ) {
                FilledTonalButton(
                    onClick = onRefresh,
                    modifier = Modifier.testTag("servers.retry"),
                ) {
                    Text(stringResource(R.string.try_again))
                }
            }
        }

        else -> {
            Placeholder(title = stringResource(R.string.servers_loading), modifier = modifier) {
                CircularProgressIndicator()
            }
        }
    }
}

@Composable
private fun AccountMenu(
    onSignOut: () -> Unit,
    modifier: Modifier = Modifier,
) {
    var isMenuOpen by rememberSaveable { mutableStateOf(false) }
    var isConfirming by rememberSaveable { mutableStateOf(false) }
    Box(modifier = modifier) {
        IconButton(onClick = { isMenuOpen = true }, modifier = Modifier.testTag("servers.menu")) {
            Icon(
                painter = painterResource(R.drawable.ic_more_vert),
                contentDescription = stringResource(R.string.servers_more),
            )
        }
        DropdownMenu(expanded = isMenuOpen, onDismissRequest = { isMenuOpen = false }) {
            DropdownMenuItem(
                text = { Text(stringResource(R.string.servers_sign_out)) },
                onClick = {
                    isMenuOpen = false
                    isConfirming = true
                },
                modifier = Modifier.testTag("servers.signOut"),
            )
        }
    }
    if (isConfirming) {
        AlertDialog(
            onDismissRequest = { isConfirming = false },
            title = { Text(stringResource(R.string.servers_sign_out_title)) },
            text = { Text(stringResource(R.string.servers_sign_out_detail)) },
            confirmButton = {
                TextButton(
                    onClick = {
                        isConfirming = false
                        onSignOut()
                    },
                    modifier = Modifier.testTag("servers.confirmSignOut"),
                ) {
                    Text(stringResource(R.string.servers_sign_out))
                }
            },
            dismissButton = {
                TextButton(onClick = { isConfirming = false }) {
                    Text(stringResource(R.string.servers_cancel))
                }
            },
        )
    }
}

@Composable
private fun Placeholder(
    title: String,
    modifier: Modifier = Modifier,
    detail: String? = null,
    content: @Composable () -> Unit = {},
) {
    Column(
        modifier =
            modifier
                .verticalScroll(rememberScrollState())
                .padding(Metrics.spacing),
        horizontalAlignment = Alignment.CenterHorizontally,
        verticalArrangement = Arrangement.spacedBy(Metrics.spacing, Alignment.CenterVertically),
    ) {
        Text(
            text = title,
            style = MaterialTheme.typography.titleLarge,
            textAlign = TextAlign.Center,
            modifier = Modifier.fillMaxWidth(),
        )
        detail?.let {
            Text(
                text = it,
                style = MaterialTheme.typography.bodyMedium,
                color = MaterialTheme.colorScheme.onSurfaceVariant,
                textAlign = TextAlign.Center,
                modifier = Modifier.fillMaxWidth(),
            )
        }
        content()
    }
}
