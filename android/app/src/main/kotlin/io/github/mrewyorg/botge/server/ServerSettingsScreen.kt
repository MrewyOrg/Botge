package io.github.mrewyorg.botge.server

import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.widthIn
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.verticalScroll
import androidx.compose.material3.AlertDialog
import androidx.compose.material3.CircularProgressIndicator
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.FilledTonalButton
import androidx.compose.material3.ListItem
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Scaffold
import androidx.compose.material3.SnackbarHost
import androidx.compose.material3.SnackbarHostState
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.material3.TopAppBar
import androidx.compose.material3.pulltorefresh.PullToRefreshBox
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.saveable.rememberSaveable
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.text.style.TextOverflow
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.api.SharedGuild
import io.github.mrewyorg.botge.servers.userMessage
import io.github.mrewyorg.botge.ui.Metrics
import io.github.mrewyorg.botge.ui.Placeholder

/**
 * A server's voice settings and emote policy for administrators, and everyone's own emote border.
 * Edits are drafts until Save; Discard restores the saved values after a confirmation.
 *
 * @param guild The server shown.
 * @param state What to show.
 * @param actions What the settings can ask for.
 * @param modifier Modifier for the screen.
 */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun ServerSettingsScreen(
    guild: SharedGuild,
    state: ServerSettingsUiState,
    actions: ServerSettingsActions,
    modifier: Modifier = Modifier,
) {
    val snackbar = remember { SnackbarHostState() }
    val message = state.message
    val messageText =
        when (message) {
            ServerMessage.Saved -> stringResource(R.string.server_saved)
            is ServerMessage.Failed -> message.error.userMessage
            null -> null
        }
    LaunchedEffect(message) {
        if (messageText != null) {
            snackbar.showSnackbar(messageText)
            actions.onMessageShown()
        }
    }
    Scaffold(
        modifier = modifier,
        topBar = {
            TopAppBar(
                title = {
                    Column {
                        Text(stringResource(R.string.server_title))
                        Text(
                            text = guild.name,
                            style = MaterialTheme.typography.bodySmall,
                            maxLines = 1,
                            overflow = TextOverflow.Ellipsis,
                        )
                    }
                },
                actions = { SaveActions(state, actions) },
            )
        },
        snackbarHost = { SnackbarHost(snackbar) },
    ) { padding ->
        Box(modifier = Modifier.padding(padding).fillMaxSize()) {
            SettingsContent(state, actions)
        }
    }
}

/**
 * Discard, with a confirmation, and Save.
 *
 * @param state What the settings show.
 * @param actions What the settings can ask for.
 */
@Composable
private fun SaveActions(
    state: ServerSettingsUiState,
    actions: ServerSettingsActions,
) {
    var isConfirmingDiscard by rememberSaveable { mutableStateOf(false) }
    Row(verticalAlignment = Alignment.CenterVertically) {
        if (state.hasChanges) {
            TextButton(
                onClick = { isConfirmingDiscard = true },
                enabled = !state.isSaving,
                modifier = Modifier.testTag("server.discard"),
            ) {
                Text(stringResource(R.string.server_discard))
            }
        }
        if (state.isSaving) {
            CircularProgressIndicator(modifier = Modifier.padding(horizontal = Metrics.spacing))
        } else {
            TextButton(
                onClick = actions.onSave,
                enabled = state.canSave,
                modifier = Modifier.testTag("server.save"),
            ) {
                Text(stringResource(R.string.server_save))
            }
        }
        if (isConfirmingDiscard) {
            AlertDialog(
                onDismissRequest = { isConfirmingDiscard = false },
                title = { Text(stringResource(R.string.server_discard_title)) },
                text = { Text(stringResource(R.string.server_discard_detail)) },
                confirmButton = {
                    TextButton(
                        onClick = {
                            isConfirmingDiscard = false
                            actions.onDiscard()
                        },
                        modifier = Modifier.testTag("server.confirmDiscard"),
                    ) {
                        Text(stringResource(R.string.server_discard_confirm))
                    }
                },
                dismissButton = {
                    TextButton(onClick = { isConfirmingDiscard = false }) {
                        Text(stringResource(R.string.cancel))
                    }
                },
            )
        }
    }
}

/**
 * The settings, or the loading or failure state.
 *
 * @param state What the settings show.
 * @param actions What the settings can ask for.
 */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
private fun SettingsContent(
    state: ServerSettingsUiState,
    actions: ServerSettingsActions,
) {
    val failure = state.failure
    when {
        failure != null && !state.hasLoadedBorder -> {
            Placeholder(
                title = stringResource(R.string.server_unavailable),
                detail = failure.userMessage,
                modifier = Modifier.fillMaxSize(),
            ) {
                FilledTonalButton(
                    onClick = actions.onRefresh,
                    modifier = Modifier.testTag("server.retry"),
                ) {
                    Text(stringResource(R.string.try_again))
                }
            }
        }

        !state.hasLoaded -> {
            Placeholder(
                title = stringResource(R.string.server_loading),
                modifier = Modifier.fillMaxSize(),
            ) {
                CircularProgressIndicator()
            }
        }

        else -> {
            PullToRefreshBox(
                isRefreshing = state.isLoading,
                onRefresh = actions.onRefresh,
                modifier = Modifier.fillMaxSize(),
            ) {
                SettingsForm(state, actions)
            }
        }
    }
}

/** Keeps the form a readable width on tablets. */
private val readable = Modifier.widthIn(max = Metrics.readableWidth)

/**
 * The sections the member may change.
 *
 * @param state What the settings show.
 * @param actions What the settings can ask for.
 */
@Composable
private fun SettingsForm(
    state: ServerSettingsUiState,
    actions: ServerSettingsActions,
) {
    Box(
        contentAlignment = Alignment.TopCenter,
        modifier = Modifier.fillMaxSize().verticalScroll(rememberScrollState()),
    ) {
        Column(
            modifier = readable.fillMaxWidth().testTag("server.form"),
        ) {
            if (state.isAdministrator) {
                VoiceSection(state, actions.onVoiceChange)
                EmoteSourcesSection(state.drafts.policy, actions.onPolicyChange)
                EmoteManagersSection(state, actions)
            } else {
                ListItem(
                    modifier = Modifier.testTag("server.memberNote"),
                ) {
                    Text(stringResource(R.string.server_member_note))
                }
            }
            BorderSection(state.drafts, actions.onBorderEnabledChange, actions.onBorderPick)
        }
    }
}
