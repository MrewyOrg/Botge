package io.github.mrewyorg.botge.history

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ColumnScope
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.widthIn
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.items
import androidx.compose.foundation.lazy.rememberLazyListState
import androidx.compose.material3.AlertDialog
import androidx.compose.material3.Button
import androidx.compose.material3.ButtonDefaults
import androidx.compose.material3.Card
import androidx.compose.material3.CircularProgressIndicator
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.LinearProgressIndicator
import androidx.compose.material3.ListItem
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Scaffold
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.material3.TopAppBar
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.saveable.rememberSaveable
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.painterResource
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.semantics.heading
import androidx.compose.ui.semantics.semantics
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.api.CatalogRestorePreview
import io.github.mrewyorg.botge.core.api.CatalogRevision
import io.github.mrewyorg.botge.core.api.EmotePolicy
import io.github.mrewyorg.botge.servers.userMessage
import io.github.mrewyorg.botge.ui.Metrics
import io.github.mrewyorg.botge.ui.Placeholder
import java.time.Instant
import java.time.ZoneId
import java.time.format.DateTimeFormatter
import java.time.format.FormatStyle

/**
 * A server's saved catalog revisions; tapping one shows what restoring it would change.
 *
 * @param state What to show.
 * @param onBack Returns to the emotes.
 * @param onRefresh Reloads the revisions.
 * @param onPreview Shows what restoring a revision would change.
 * @param onRestore Restores the reviewed preview after the administrator confirms.
 * @param modifier Modifier for the screen.
 * @param zone The time zone revision times show in.
 */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun CatalogHistoryScreen(
    state: CatalogHistoryUiState,
    onBack: () -> Unit,
    onRefresh: () -> Unit,
    onPreview: (Long) -> Unit,
    onRestore: (CatalogRestorePreview) -> Unit,
    modifier: Modifier = Modifier,
    zone: ZoneId = ZoneId.systemDefault(),
) {
    Scaffold(
        modifier = modifier,
        topBar = {
            TopAppBar(
                title = { Text(stringResource(R.string.history_title)) },
                navigationIcon = {
                    IconButton(onClick = onBack, modifier = Modifier.testTag("history.back")) {
                        Icon(
                            painter = painterResource(R.drawable.ic_arrow_back),
                            contentDescription = stringResource(R.string.back),
                        )
                    }
                },
                actions = {
                    IconButton(
                        onClick = onRefresh,
                        enabled = !state.isBusy,
                        modifier = Modifier.testTag("history.refresh"),
                    ) {
                        Icon(
                            painter = painterResource(R.drawable.ic_refresh),
                            contentDescription = stringResource(R.string.history_refresh),
                        )
                    }
                },
            )
        },
    ) { padding ->
        Column(
            modifier = Modifier.padding(padding).fillMaxSize(),
            horizontalAlignment = Alignment.CenterHorizontally,
        ) {
            if (state.isBusy && state.history != null) {
                LinearProgressIndicator(modifier = Modifier.fillMaxWidth())
            }
            HistoryContent(
                state = state,
                onPreview = onPreview,
                onRestore = onRestore,
                zone = zone,
                modifier = Modifier.widthIn(max = Metrics.readableWidth).fillMaxSize(),
            )
        }
    }
}

@Composable
private fun HistoryContent(
    state: CatalogHistoryUiState,
    onPreview: (Long) -> Unit,
    onRestore: (CatalogRestorePreview) -> Unit,
    zone: ZoneId,
    modifier: Modifier = Modifier,
) {
    val history = state.history
    val note = state.note
    if (history == null) {
        Placeholder(
            title = note ?: stringResource(R.string.history_loading),
            modifier = modifier,
        ) {
            if (state.isBusy) {
                CircularProgressIndicator()
            }
        }
        return
    }
    val listState = rememberLazyListState()
    // A new preview or result appears above the revisions; bring it into view.
    LaunchedEffect(state.preview, note) {
        if (state.preview != null || note != null) {
            listState.animateScrollToItem(0)
        }
    }
    LazyColumn(state = listState, modifier = modifier.testTag("history.list")) {
        note?.let { text ->
            item(key = "note") {
                Text(
                    text = text,
                    color = MaterialTheme.colorScheme.onSurfaceVariant,
                    modifier = Modifier.padding(Metrics.spacing).testTag("history.note"),
                )
            }
        }
        state.preview?.let { preview ->
            item(key = "preview") { PreviewCard(preview, state.isRestoreBlocked, onRestore) }
        }
        item(key = "current") {
            Text(
                text = stringResource(R.string.history_current, history.currentRevision),
                style = MaterialTheme.typography.titleSmall,
                color = MaterialTheme.colorScheme.primary,
                modifier = Modifier.padding(Metrics.spacing).semantics { heading() },
            )
        }
        if (history.revisions.isEmpty()) {
            item(key = "empty") {
                Text(
                    stringResource(R.string.history_empty),
                    modifier = Modifier.padding(Metrics.spacing),
                )
            }
        }
        items(history.revisions, key = CatalogRevision::revision) { revision ->
            RevisionRow(
                revision,
                zone,
                enabled = !state.isBusy,
                onClick = { onPreview(revision.revision) },
            )
        }
    }
}

/** The restore result or failure to show above the list. */
private val CatalogHistoryUiState.note: String?
    @Composable
    get() {
        val restored = restoredRevision
        return when {
            restored != null && needsReload -> {
                stringResource(
                    R.string.history_saved_reload,
                    restored,
                )
            }

            restored != null -> {
                stringResource(R.string.history_saved, restored)
            }

            else -> {
                failure?.userMessage
            }
        }
    }

@Composable
private fun RevisionRow(
    revision: CatalogRevision,
    zone: ZoneId,
    enabled: Boolean,
    onClick: () -> Unit,
    modifier: Modifier = Modifier,
) {
    val edit = revision.edit
    val time =
        DateTimeFormatter
            .ofLocalizedDateTime(FormatStyle.MEDIUM, FormatStyle.SHORT)
            .withZone(zone)
            .format(Instant.ofEpochSecond(revision.recordedAt))
    val restoredFrom = edit.revision
    ListItem(
        onClick = onClick,
        enabled = enabled,
        modifier = modifier.testTag("history.revision.${revision.revision}"),
        supportingContent = {
            Column {
                when {
                    edit.name != null -> {
                        Text(edit.name.orEmpty())
                    }

                    restoredFrom != null -> {
                        Text(
                            stringResource(R.string.history_restored_from, restoredFrom),
                        )
                    }
                }
                Text(stringResource(R.string.history_revision_line, revision.revision, time))
                revision.actorId?.let { Text(stringResource(R.string.history_actor, it)) }
            }
        },
    ) {
        Text(stringResource(edit.type.label))
    }
}

/** The title of each kind of change; types from newer servers read as a generic change. */
private val String.label: Int
    get() =
        when (this) {
            "baseline" -> R.string.history_baseline
            "added" -> R.string.history_added
            "removed" -> R.string.history_removed
            "settings" -> R.string.history_settings
            "restored" -> R.string.history_restored
            else -> R.string.history_changed
        }

@Composable
private fun PreviewCard(
    preview: CatalogRestorePreview,
    isBlocked: Boolean,
    onRestore: (CatalogRestorePreview) -> Unit,
    modifier: Modifier = Modifier,
) {
    var isConfirming by rememberSaveable { mutableStateOf(false) }
    Card(modifier = modifier.fillMaxWidth().padding(Metrics.spacing).testTag("history.preview")) {
        // Full width, so the restore button lines up with the card's end on wide screens too.
        Column(
            modifier = Modifier.fillMaxWidth().padding(Metrics.spacing),
            verticalArrangement = Arrangement.spacedBy(Metrics.tightSpacing),
        ) {
            Text(
                text = stringResource(R.string.history_preview_title, preview.targetRevision),
                style = MaterialTheme.typography.titleMedium,
                modifier = Modifier.semantics { heading() },
            )
            Changes(stringResource(R.string.add), preview.added.joinToString(", "))
            Changes(
                stringResource(R.string.remove),
                preview.removed.joinToString(", "),
            )
            Changes(
                stringResource(R.string.history_preview_update),
                preview.updated.joinToString(", "),
            )
            if (preview.orderChanged) {
                Text(
                    stringResource(R.string.history_preview_order),
                    style = MaterialTheme.typography.bodyMedium,
                )
            }
            SettingsChange(preview.currentSettings, preview.restoredSettings)
            RestoreAction(preview.hasChanges, isBlocked, onRestore = { isConfirming = true })
        }
    }
    if (isConfirming) {
        RestoreConfirmation(
            onConfirm = {
                isConfirming = false
                onRestore(preview)
            },
            onDismiss = { isConfirming = false },
        )
    }
}

/**
 * Restore, or why there is nothing to restore or restoring must wait for the settings.
 *
 * @param hasChanges Whether the revision differs from the saved catalog.
 * @param isBlocked Whether the server settings have unsaved changes.
 * @param onRestore Asks to confirm the restore.
 */
@Composable
private fun ColumnScope.RestoreAction(
    hasChanges: Boolean,
    isBlocked: Boolean,
    onRestore: () -> Unit,
) {
    when {
        hasChanges && isBlocked -> {
            Text(
                stringResource(R.string.history_unsaved_settings),
                color = MaterialTheme.colorScheme.onSurfaceVariant,
                modifier = Modifier.testTag("history.blocked"),
            )
        }

        hasChanges -> {
            Button(
                onClick = onRestore,
                colors =
                    ButtonDefaults.buttonColors(
                        containerColor = MaterialTheme.colorScheme.error,
                        contentColor = MaterialTheme.colorScheme.onError,
                    ),
                modifier = Modifier.align(Alignment.End).testTag("history.restore"),
            ) {
                Text(stringResource(R.string.history_restore))
            }
        }

        else -> {
            Text(
                stringResource(R.string.history_no_changes),
                color = MaterialTheme.colorScheme.onSurfaceVariant,
            )
        }
    }
}

@Composable
private fun SettingsChange(
    current: EmotePolicy,
    restored: EmotePolicy,
    modifier: Modifier = Modifier,
) {
    if (current != restored) {
        Column(
            modifier = modifier,
            verticalArrangement = Arrangement.spacedBy(Metrics.tightSpacing),
        ) {
            Labeled(stringResource(R.string.history_preview_current_settings), policy(current))
            Labeled(stringResource(R.string.history_preview_restored_settings), policy(restored))
        }
    }
}

@Composable
private fun RestoreConfirmation(
    onConfirm: () -> Unit,
    onDismiss: () -> Unit,
    modifier: Modifier = Modifier,
) {
    AlertDialog(
        onDismissRequest = onDismiss,
        modifier = modifier,
        title = { Text(stringResource(R.string.history_confirm_title)) },
        text = { Text(stringResource(R.string.history_confirm_detail)) },
        confirmButton = {
            TextButton(onClick = onConfirm, modifier = Modifier.testTag("history.confirm")) {
                Text(stringResource(R.string.history_confirm))
            }
        },
        dismissButton = {
            TextButton(onClick = onDismiss) {
                Text(stringResource(R.string.cancel))
            }
        },
    )
}

@Composable
private fun Changes(
    title: String,
    names: String,
    modifier: Modifier = Modifier,
) {
    if (names.isNotEmpty()) {
        Labeled(title, names, modifier)
    }
}

@Composable
private fun Labeled(
    title: String,
    value: String,
    modifier: Modifier = Modifier,
) {
    Column(modifier = modifier) {
        Text(
            text = title,
            style = MaterialTheme.typography.labelMedium,
            color = MaterialTheme.colorScheme.onSurfaceVariant,
        )
        Text(value, style = MaterialTheme.typography.bodyMedium)
    }
}

@Composable
private fun policy(value: EmotePolicy): String {
    val set = value.sevenTvSet ?: stringResource(R.string.history_off)
    val everyone =
        stringResource(if (value.allowsEveryone) R.string.history_on else R.string.history_off)
    val roles =
        if (value.allowedRoleIds.isEmpty()) {
            stringResource(R.string.history_none)
        } else {
            value.allowedRoleIds.joinToString(", ")
        }
    return stringResource(R.string.history_policy, set, everyone, roles)
}
