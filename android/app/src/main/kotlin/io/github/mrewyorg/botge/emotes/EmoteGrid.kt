package io.github.mrewyorg.botge.emotes

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.PaddingValues
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.lazy.grid.GridCells
import androidx.compose.foundation.lazy.grid.GridItemSpan
import androidx.compose.foundation.lazy.grid.LazyGridState
import androidx.compose.foundation.lazy.grid.LazyVerticalGrid
import androidx.compose.foundation.lazy.grid.items
import androidx.compose.foundation.lazy.grid.rememberLazyGridState
import androidx.compose.material3.CircularProgressIndicator
import androidx.compose.material3.FilledTonalButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.rememberUpdatedState
import androidx.compose.runtime.snapshotFlow
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.text.style.TextAlign
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.api.CatalogEmote
import io.github.mrewyorg.botge.servers.userMessage
import io.github.mrewyorg.botge.ui.Metrics
import kotlinx.coroutines.flow.filter

/**
 * The emote grid; for a ranking it loads the next page whenever its end comes into view.
 *
 * @param state What the screen shows.
 * @param onOpen Opens an emote's preview.
 * @param onToggle Picks or unpicks an emote while selecting.
 * @param onStartSelecting Starts selecting with an emote.
 * @param onLoadMore Loads the ranking's next page.
 * @param onRetry Retries a failed page.
 * @param modifier Modifier for the grid.
 * @param gridState The grid's scroll position.
 */
@Composable
fun EmoteGrid(
    state: EmotesUiState,
    onOpen: (CatalogEmote) -> Unit,
    onToggle: (CatalogEmote) -> Unit,
    onStartSelecting: (CatalogEmote) -> Unit,
    onLoadMore: () -> Unit,
    onRetry: () -> Unit,
    modifier: Modifier = Modifier,
    gridState: LazyGridState = rememberLazyGridState(),
) {
    val emotes = state.emotes
    val discovery = state.discovery
    val loadMore by rememberUpdatedState(onLoadMore)
    if (discovery != null) {
        // Keyed on the item count as well, so a short page that leaves the end in view loads the
        // next one too, and every page loads, not just the first.
        LaunchedEffect(gridState, discovery.filter) {
            snapshotFlow {
                val info = gridState.layoutInfo
                val last = info.visibleItemsInfo.lastOrNull()?.index ?: -1
                (last >= info.totalItemsCount - LOAD_AHEAD) to info.totalItemsCount
            }.filter { (isNearEnd, _) -> isNearEnd }
                .collect { loadMore() }
        }
    }
    LazyVerticalGrid(
        columns = GridCells.Adaptive(Metrics.emoteColumnWidth),
        state = gridState,
        contentPadding = PaddingValues(Metrics.tightSpacing),
        modifier = modifier.testTag("emotes.grid"),
    ) {
        items(emotes, key = CatalogEmote::id) { emote ->
            val canSelect = state.canSelect(emote)
            EmoteTile(
                emote = emote,
                selection = if (state.isSelecting) emote.sevenTvId in state.selectedIds else null,
                isEnabled = !state.isSelecting || canSelect,
                onClick = { if (state.isSelecting) onToggle(emote) else onOpen(emote) },
                onLongClick =
                    {
                        onStartSelecting(
                            emote,
                        )
                    }.takeIf { canSelect && !state.isSelecting },
            )
        }
        if (discovery != null) {
            item(span = { GridItemSpan(maxLineSpan) }, key = "footer", contentType = "footer") {
                Footer(discovery, isEmpty = emotes.isEmpty(), onRetry = onRetry)
            }
        }
    }
}

@Composable
private fun Footer(
    discovery: DiscoveryState,
    isEmpty: Boolean,
    onRetry: () -> Unit,
    modifier: Modifier = Modifier,
) {
    val failure = discovery.failure
    Column(
        modifier = modifier.fillMaxWidth().padding(Metrics.spacing).testTag("emotes.footer"),
        horizontalAlignment = Alignment.CenterHorizontally,
        verticalArrangement = Arrangement.spacedBy(Metrics.tightSpacing),
    ) {
        when {
            failure != null -> {
                FooterText(failure.userMessage)
                FilledTonalButton(
                    onClick = onRetry,
                    modifier = Modifier.testTag("emotes.retryPage"),
                ) {
                    Text(stringResource(R.string.try_again))
                }
            }

            discovery.isLoading || discovery.hasMore -> {
                CircularProgressIndicator()
            }

            isEmpty -> {
                FooterText(stringResource(R.string.emotes_empty_filtered))
            }

            else -> {
                FooterText(stringResource(R.string.emotes_end))
            }
        }
    }
}

@Composable
private fun FooterText(
    text: String,
    modifier: Modifier = Modifier,
) {
    Text(
        text = text,
        style = MaterialTheme.typography.bodyMedium,
        color = MaterialTheme.colorScheme.onSurfaceVariant,
        textAlign = TextAlign.Center,
        modifier = modifier,
    )
}

/** Items from the end at which the next page starts loading. */
private const val LOAD_AHEAD = 12
