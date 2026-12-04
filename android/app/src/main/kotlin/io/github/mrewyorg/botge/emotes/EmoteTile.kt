package io.github.mrewyorg.botge.emotes

import androidx.compose.foundation.ExperimentalFoundationApi
import androidx.compose.foundation.background
import androidx.compose.foundation.combinedClickable
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.material3.Icon
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.alpha
import androidx.compose.ui.draw.clip
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.painterResource
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.semantics.selected
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.style.TextAlign
import androidx.compose.ui.text.style.TextOverflow
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.api.CatalogEmote
import io.github.mrewyorg.botge.ui.Metrics

/**
 * One emote in the grid: its image and name, with a check mark while selecting.
 *
 * @param emote The emote.
 * @param selection Whether the tile is picked, or `null` outside selection mode.
 * @param isEnabled Whether the tile responds; unselectable tiles dim while selecting.
 * @param onClick Opens the preview or toggles the pick.
 * @param onLongClick Starts selecting with this emote, or `null` when it cannot be picked.
 * @param modifier Modifier for the tile.
 */
@OptIn(ExperimentalFoundationApi::class)
@Composable
fun EmoteTile(
    emote: CatalogEmote,
    selection: Boolean?,
    isEnabled: Boolean,
    onClick: () -> Unit,
    onLongClick: (() -> Unit)?,
    modifier: Modifier = Modifier,
) {
    val clickLabel =
        stringResource(
            when (selection) {
                null -> R.string.emotes_preview_action
                true -> R.string.emotes_deselect_action
                false -> R.string.emotes_select_action
            },
        )
    val clicks =
        Modifier.combinedClickable(
            enabled = isEnabled,
            onClickLabel = clickLabel,
            onClick = onClick,
            onLongClickLabel = stringResource(R.string.emotes_select),
            onLongClick = onLongClick,
        )
    Box(
        modifier =
            modifier
                .clip(MaterialTheme.shapes.medium)
                .then(clicks)
                .selectionSemantics(selection)
                .alpha(if (isEnabled) 1f else DIMMED_ALPHA)
                .testTag("emote.${emote.name}")
                .padding(Metrics.tightSpacing),
    ) {
        Column(
            modifier = Modifier.fillMaxWidth(),
            horizontalAlignment = Alignment.CenterHorizontally,
            verticalArrangement = Arrangement.spacedBy(Metrics.tightSpacing),
        ) {
            EmoteImage(emote, Modifier.size(Metrics.emoteTileSize), isDecorative = true)
            Text(
                text = emote.name,
                style = MaterialTheme.typography.labelMedium,
                maxLines = 1,
                overflow = TextOverflow.Ellipsis,
                textAlign = TextAlign.Center,
                modifier = Modifier.fillMaxWidth(),
            )
        }
        TileBadge(selection, emote.isAdded, Modifier.align(Alignment.TopEnd))
    }
}

@Composable
private fun TileBadge(
    selection: Boolean?,
    isAdded: Boolean,
    modifier: Modifier = Modifier,
) {
    when {
        selection == true -> {
            Icon(
                painter = painterResource(R.drawable.ic_check_circle),
                // The tile's selected state already says this.
                contentDescription = null,
                tint = MaterialTheme.colorScheme.primary,
                modifier = modifier,
            )
        }

        selection == false -> {
            Icon(
                painter = painterResource(R.drawable.ic_circle),
                contentDescription = null,
                tint = MaterialTheme.colorScheme.outline,
                modifier = modifier,
            )
        }

        isAdded -> {
            Text(
                text = stringResource(R.string.emotes_added_badge),
                style = MaterialTheme.typography.labelSmall,
                color = MaterialTheme.colorScheme.onTertiaryContainer,
                modifier =
                    modifier
                        .clip(MaterialTheme.shapes.extraSmall)
                        .background(MaterialTheme.colorScheme.tertiaryContainer)
                        .padding(horizontal = Metrics.badgePadding),
            )
        }
    }
}

/** How strongly tiles that cannot be picked fade while selecting. */
private const val DIMMED_ALPHA = 0.38f

/**
 * Tells accessibility services whether the tile is picked, while selecting.
 *
 * @receiver The tile's modifier.
 * @param selection Whether the tile is picked, or `null` outside selection mode.
 * @return The modifier with the selection state.
 */
private fun Modifier.selectionSemantics(selection: Boolean?): Modifier =
    if (selection == null) this else semantics { selected = selection }
