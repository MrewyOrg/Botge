package io.github.mrewyorg.botge.emotes

import androidx.activity.compose.BackHandler
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.AlertDialog
import androidx.compose.material3.Badge
import androidx.compose.material3.BadgedBox
import androidx.compose.material3.CircularProgressIndicator
import androidx.compose.material3.DropdownMenu
import androidx.compose.material3.DropdownMenuItem
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.FilledTonalButton
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.OutlinedTextField
import androidx.compose.material3.Scaffold
import androidx.compose.material3.SegmentedButton
import androidx.compose.material3.SegmentedButtonDefaults
import androidx.compose.material3.SingleChoiceSegmentedButtonRow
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
import androidx.compose.ui.focus.FocusRequester
import androidx.compose.ui.focus.focusRequester
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.painterResource
import androidx.compose.ui.res.pluralStringResource
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.semantics.clearAndSetSemantics
import androidx.compose.ui.text.style.TextOverflow
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.api.CatalogEmote
import io.github.mrewyorg.botge.core.api.SharedGuild
import io.github.mrewyorg.botge.core.emotes.EmoteFilter
import io.github.mrewyorg.botge.servers.userMessage
import io.github.mrewyorg.botge.ui.Metrics
import io.github.mrewyorg.botge.ui.Placeholder

/**
 * A server's emotes and the 7TV rankings, with search, filters, a preview and batch changes.
 *
 * @param guild The selected server.
 * @param state What to show.
 * @param actions What the controls do.
 * @param modifier Modifier for the screen.
 * @param searchFocus Puts the cursor in the search field each time it grows, as the Search emotes
 *   shortcut asks.
 */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun EmotesScreen(
    guild: SharedGuild,
    state: EmotesUiState,
    actions: EmotesActions,
    modifier: Modifier = Modifier,
    searchFocus: Int = 0,
) {
    val snackbar = remember { SnackbarHostState() }
    var previewed by remember { mutableStateOf<CatalogEmote?>(null) }
    var showsFilters by rememberSaveable { mutableStateOf(false) }
    val message = state.message
    val messageText = message?.snackbarText
    LaunchedEffect(message) {
        if (messageText != null) {
            snackbar.showSnackbar(messageText)
            actions.onMessageShown()
        }
    }
    // System back leaves selection mode, as the close button does.
    BackHandler(enabled = state.isSelecting, onBack = actions.onStopSelecting)
    Scaffold(
        modifier = modifier,
        topBar = { EmotesTopBar(guild, state, actions) },
        snackbarHost = { SnackbarHost(snackbar) },
    ) { padding ->
        Column(modifier = Modifier.padding(padding).fillMaxSize()) {
            Controls(state, actions, searchFocus, onShowFilters = { showsFilters = true })
            PullToRefreshBox(
                isRefreshing = state.isLoadingCatalog && state.catalog != null,
                onRefresh = actions.onRefresh,
                modifier = Modifier.fillMaxSize(),
            ) {
                EmotesContent(
                    state = state,
                    actions = actions,
                    onOpen = { previewed = it },
                    modifier = Modifier.fillMaxSize(),
                )
            }
        }
    }
    previewed?.let { shown ->
        // The preview follows the catalog, so an emote just added shows as added.
        val emote = state.emotes.firstOrNull { it.id == shown.id } ?: shown
        EmotePreviewSheet(
            emote = emote,
            guildName = guild.name,
            canAdd = state.canAdd(emote),
            canRemove = state.canRemove(emote),
            isSaving = state.isSaving,
            onAdd = { actions.onAdd(emote) },
            onRemove = { actions.onRemove(emote) },
            onDismiss = { previewed = null },
        )
    }
    if (showsFilters) {
        EmoteFilterSheet(
            filter = state.filter,
            offersAddedOnly = state.source == EmotesSource.Server,
            onChange = actions.onFilterChange,
            onDismiss = { showsFilters = false },
        )
    }
}

@OptIn(ExperimentalMaterial3Api::class)
@Composable
private fun EmotesTopBar(
    guild: SharedGuild,
    state: EmotesUiState,
    actions: EmotesActions,
    modifier: Modifier = Modifier,
) {
    var isConfirmingRemoval by rememberSaveable { mutableStateOf(false) }
    if (state.isSelecting) {
        SelectionTopBar(
            state = state,
            onStop = actions.onStopSelecting,
            onApply = {
                if (state.source == EmotesSource.Server) {
                    isConfirmingRemoval = true
                } else {
                    actions.onApplySelection()
                }
            },
            modifier = modifier,
        )
    } else {
        TopAppBar(
            modifier = modifier,
            title = { Text(guild.name, maxLines = 1, overflow = TextOverflow.Ellipsis) },
            actions = { EmotesMenu(guild, state, actions) },
        )
    }
    if (isConfirmingRemoval) {
        RemovalConfirmation(
            count = state.selectedIds.size,
            guildName = guild.name,
            onConfirm = {
                isConfirmingRemoval = false
                actions.onApplySelection()
            },
            onDismiss = { isConfirmingRemoval = false },
        )
    }
}

@OptIn(ExperimentalMaterial3Api::class)
@Composable
private fun SelectionTopBar(
    state: EmotesUiState,
    onStop: () -> Unit,
    onApply: () -> Unit,
    modifier: Modifier = Modifier,
) {
    val count = state.selectedIds.size
    TopAppBar(
        modifier = modifier,
        navigationIcon = {
            IconButton(onClick = onStop, modifier = Modifier.testTag("emotes.cancelSelection")) {
                Icon(
                    painter = painterResource(R.drawable.ic_close),
                    contentDescription = stringResource(R.string.emotes_cancel_selection),
                )
            }
        },
        title = { Text(pluralStringResource(R.plurals.emotes_selection_title, count, count)) },
        actions = {
            TextButton(
                onClick = onApply,
                enabled = count > 0 && !state.isSaving,
                modifier = Modifier.testTag("emotes.applySelection"),
            ) {
                val label =
                    if (state.source == EmotesSource.Server) {
                        R.string.remove
                    } else {
                        R.string.add
                    }
                Text(stringResource(label))
            }
        },
    )
}

@Composable
private fun RemovalConfirmation(
    count: Int,
    guildName: String,
    onConfirm: () -> Unit,
    onDismiss: () -> Unit,
    modifier: Modifier = Modifier,
) {
    AlertDialog(
        onDismissRequest = onDismiss,
        modifier = modifier,
        title = {
            Text(pluralStringResource(R.plurals.emotes_remove_selected_title, count, count))
        },
        text = { Text(stringResource(R.string.emotes_remove_detail, guildName)) },
        confirmButton = {
            TextButton(onClick = onConfirm, modifier = Modifier.testTag("emotes.confirmRemoval")) {
                Text(stringResource(R.string.remove))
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
private fun EmotesMenu(
    guild: SharedGuild,
    state: EmotesUiState,
    actions: EmotesActions,
    modifier: Modifier = Modifier,
) {
    val offersSelection = state.canManage
    if (!offersSelection && !guild.isAdministrator) {
        return
    }
    var isOpen by rememberSaveable { mutableStateOf(false) }
    Box(modifier = modifier) {
        IconButton(onClick = { isOpen = true }, modifier = Modifier.testTag("emotes.menu")) {
            Icon(
                painter = painterResource(R.drawable.ic_more_vert),
                contentDescription = stringResource(R.string.more_options),
            )
        }
        DropdownMenu(expanded = isOpen, onDismissRequest = { isOpen = false }) {
            if (offersSelection) {
                DropdownMenuItem(
                    text = { Text(stringResource(R.string.emotes_select)) },
                    leadingIcon = { MenuIcon(R.drawable.ic_select) },
                    onClick = {
                        isOpen = false
                        actions.onStartSelecting()
                    },
                    modifier = Modifier.testTag("emotes.select"),
                )
            }
            if (guild.isAdministrator) {
                DropdownMenuItem(
                    text = { Text(stringResource(R.string.history_title)) },
                    leadingIcon = { MenuIcon(R.drawable.ic_history) },
                    onClick = {
                        isOpen = false
                        actions.onOpenHistory()
                    },
                    modifier = Modifier.testTag("emotes.history"),
                )
            }
        }
    }
}

@OptIn(ExperimentalMaterial3Api::class)
@Composable
private fun Controls(
    state: EmotesUiState,
    actions: EmotesActions,
    searchFocus: Int,
    onShowFilters: () -> Unit,
    modifier: Modifier = Modifier,
) {
    val focus = remember { FocusRequester() }
    LaunchedEffect(searchFocus) {
        if (searchFocus > 0) {
            focus.requestFocus()
        }
    }
    Column(
        modifier = modifier.fillMaxWidth().padding(horizontal = Metrics.spacing),
        verticalArrangement = Arrangement.spacedBy(Metrics.tightSpacing),
    ) {
        val sources = EmotesSource.entries
        SingleChoiceSegmentedButtonRow(modifier = Modifier.fillMaxWidth()) {
            sources.forEachIndexed { index, source ->
                SegmentedButton(
                    selected = state.source == source,
                    onClick = { actions.onSelectSource(source) },
                    shape = SegmentedButtonDefaults.itemShape(index, sources.size),
                    modifier = Modifier.testTag("emotes.source.$source"),
                ) {
                    Text(stringResource(source.label))
                }
            }
        }
        val filter = state.filter
        OutlinedTextField(
            value = filter.query,
            onValueChange = { actions.onFilterChange(filter.copy(query = it)) },
            placeholder = { Text(stringResource(R.string.emotes_search)) },
            leadingIcon = { MenuIcon(R.drawable.ic_search) },
            trailingIcon = { SearchActions(filter, actions.onFilterChange, onShowFilters) },
            singleLine = true,
            modifier = Modifier.fillMaxWidth().focusRequester(focus).testTag("emotes.search"),
        )
    }
}

@Composable
private fun SearchActions(
    filter: EmoteFilter,
    onFilterChange: (EmoteFilter) -> Unit,
    onShowFilters: () -> Unit,
    modifier: Modifier = Modifier,
) {
    Row(modifier = modifier) {
        if (filter.query.isNotEmpty()) {
            IconButton(onClick = { onFilterChange(filter.copy(query = "")) }) {
                Icon(
                    painter = painterResource(R.drawable.ic_close),
                    contentDescription = stringResource(R.string.emotes_clear_search),
                )
            }
        }
        IconButton(onClick = onShowFilters, modifier = Modifier.testTag("emotes.filters")) {
            FilterIcon(filter.activeCount)
        }
    }
}

@Composable
private fun FilterIcon(
    activeCount: Int,
    modifier: Modifier = Modifier,
) {
    val description =
        if (activeCount > 0) {
            pluralStringResource(R.plurals.emotes_filters_active, activeCount, activeCount)
        } else {
            stringResource(R.string.emotes_filters)
        }
    BadgedBox(
        badge = {
            if (activeCount > 0) {
                // The icon's description already says how many filters are on.
                Badge(modifier = Modifier.clearAndSetSemantics {}) {
                    Text(activeCount.toString())
                }
            }
        },
        modifier = modifier,
    ) {
        Icon(
            painter = painterResource(R.drawable.ic_tune),
            contentDescription = description,
        )
    }
}

@Composable
private fun EmotesContent(
    state: EmotesUiState,
    actions: EmotesActions,
    onOpen: (CatalogEmote) -> Unit,
    modifier: Modifier = Modifier,
) {
    val catalogFailure = state.catalogFailure
    val isServer = state.source == EmotesSource.Server
    when {
        isServer && state.catalog == null && catalogFailure != null -> {
            Placeholder(
                title = stringResource(R.string.emotes_unavailable),
                detail = catalogFailure.userMessage,
                modifier = modifier,
            ) {
                FilledTonalButton(
                    onClick = actions.onRetry,
                    modifier = Modifier.testTag("emotes.retry"),
                ) {
                    Text(stringResource(R.string.try_again))
                }
            }
        }

        isServer && state.catalog == null -> {
            Placeholder(title = stringResource(R.string.emotes_loading), modifier = modifier) {
                CircularProgressIndicator()
            }
        }

        isServer && state.emotes.isEmpty() -> {
            val isFiltered = state.filter != EmoteFilter()
            Placeholder(
                title = stringResource(R.string.emotes_empty_title),
                detail =
                    stringResource(
                        if (isFiltered) {
                            R.string.emotes_empty_filtered
                        } else {
                            R.string.emotes_empty_server
                        },
                    ),
                modifier = modifier,
            )
        }

        else -> {
            EmoteGrid(
                state = state,
                onOpen = onOpen,
                onToggle = actions.onToggle,
                onStartSelecting = { emote ->
                    actions.onStartSelecting()
                    actions.onToggle(emote)
                },
                onLoadMore = actions.onLoadMore,
                onRetry = actions.onRetry,
                modifier = modifier,
            )
        }
    }
}

@Composable
private fun MenuIcon(
    icon: Int,
    modifier: Modifier = Modifier,
) {
    Icon(painterResource(icon), contentDescription = null, modifier = modifier)
}

/** The segmented button label. */
private val EmotesSource.label: Int
    get() =
        when (this) {
            EmotesSource.Server -> R.string.server
            EmotesSource.Trending -> R.string.emotes_source_trending
            EmotesSource.Top -> R.string.emotes_source_top
        }
