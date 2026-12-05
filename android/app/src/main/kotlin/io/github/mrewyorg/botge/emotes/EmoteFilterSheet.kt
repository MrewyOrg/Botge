package io.github.mrewyorg.botge.emotes

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.heightIn
import androidx.compose.foundation.layout.navigationBarsPadding
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.selection.toggleable
import androidx.compose.foundation.verticalScroll
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.ModalBottomSheet
import androidx.compose.material3.OutlinedTextField
import androidx.compose.material3.SegmentedButton
import androidx.compose.material3.SegmentedButtonDefaults
import androidx.compose.material3.SingleChoiceSegmentedButtonRow
import androidx.compose.material3.Switch
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.heading
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.unit.dp
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.emotes.EmoteFilter
import io.github.mrewyorg.botge.core.emotes.MotionFilter
import io.github.mrewyorg.botge.core.emotes.OverlayFilter
import io.github.mrewyorg.botge.ui.Metrics
import io.github.mrewyorg.botge.ui.rememberExpandedSheetState
import kotlin.enums.enumEntries

/**
 * Motion, overlay, added-only and tag filters, applied as the user changes them.
 *
 * @param filter The current filters.
 * @param offersAddedOnly Whether to offer the added-only filter, which only the catalog has.
 * @param onChange Applies changed filters.
 * @param onDismiss Closes the sheet.
 */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun EmoteFilterSheet(
    filter: EmoteFilter,
    offersAddedOnly: Boolean,
    onChange: (EmoteFilter) -> Unit,
    onDismiss: () -> Unit,
) {
    ModalBottomSheet(
        onDismissRequest = onDismiss,
        sheetState = rememberExpandedSheetState(),
        modifier = Modifier.testTag("filters.sheet"),
    ) {
        FilterControls(filter, offersAddedOnly, onChange)
    }
}

@Composable
private fun FilterControls(
    filter: EmoteFilter,
    offersAddedOnly: Boolean,
    onChange: (EmoteFilter) -> Unit,
    modifier: Modifier = Modifier,
) {
    Column(
        modifier =
            modifier
                .fillMaxWidth()
                .verticalScroll(rememberScrollState())
                .padding(horizontal = Metrics.spacing)
                .navigationBarsPadding(),
        verticalArrangement = Arrangement.spacedBy(Metrics.spacing),
    ) {
        Text(
            text = stringResource(R.string.emotes_filters),
            style = MaterialTheme.typography.titleLarge,
            modifier = Modifier.semantics { heading() },
        )
        Choice(
            title = stringResource(R.string.filter_motion),
            tag = "motion",
            selected = filter.motion,
            label = MotionFilter::label,
            onSelect = { onChange(filter.copy(motion = it)) },
        )
        Choice(
            title = stringResource(R.string.filter_overlay),
            tag = "overlay",
            selected = filter.overlay,
            label = OverlayFilter::label,
            onSelect = { onChange(filter.copy(overlay = it)) },
        )
        if (offersAddedOnly) {
            AddedOnlyRow(
                isOn = filter.showsOnlyAdded,
                onChange = { onChange(filter.copy(showsOnlyAdded = it)) },
            )
        }
        OutlinedTextField(
            value = filter.tags,
            onValueChange = { onChange(filter.copy(tags = it)) },
            label = { Text(stringResource(R.string.filter_tags)) },
            supportingText = { Text(stringResource(R.string.filter_tags_hint)) },
            singleLine = true,
            modifier = Modifier.fillMaxWidth().testTag("filters.tags"),
        )
        TextButton(
            onClick = { onChange(EmoteFilter(query = filter.query)) },
            enabled = filter.activeCount > 0,
            modifier = Modifier.align(Alignment.End).testTag("filters.reset"),
        ) {
            Text(stringResource(R.string.filter_reset))
        }
    }
}

/** The added-only row's minimum height, the minimum for accessible touch targets. */
private val minTouchHeight = 48.dp

/**
 * The added-only switch; the whole row toggles, so the switch is read and tapped with its label.
 *
 * @param isOn Whether only added emotes show.
 * @param onChange Turns the filter on or off.
 * @param modifier Modifier for the row.
 */
@Composable
private fun AddedOnlyRow(
    isOn: Boolean,
    onChange: (Boolean) -> Unit,
    modifier: Modifier = Modifier,
) {
    Row(
        verticalAlignment = Alignment.CenterVertically,
        modifier =
            modifier
                .fillMaxWidth()
                .heightIn(min = minTouchHeight)
                .testTag("filters.added")
                .toggleable(value = isOn, role = Role.Switch, onValueChange = onChange),
    ) {
        Text(
            text = stringResource(R.string.filter_only_added),
            modifier = Modifier.weight(1f),
        )
        Switch(checked = isOn, onCheckedChange = null)
    }
}

@OptIn(ExperimentalMaterial3Api::class)
@Composable
private inline fun <reified T : Enum<T>> Choice(
    title: String,
    tag: String,
    selected: T,
    crossinline label: (T) -> Int,
    crossinline onSelect: (T) -> Unit,
    modifier: Modifier = Modifier,
) {
    val options = enumEntries<T>()
    Column(modifier = modifier, verticalArrangement = Arrangement.spacedBy(Metrics.tightSpacing)) {
        Text(
            text = title,
            style = MaterialTheme.typography.titleSmall,
            modifier = Modifier.semantics { heading() },
        )
        SingleChoiceSegmentedButtonRow(modifier = Modifier.fillMaxWidth()) {
            options.forEachIndexed { index, value ->
                SegmentedButton(
                    selected = value == selected,
                    onClick = { onSelect(value) },
                    shape = SegmentedButtonDefaults.itemShape(index, options.size),
                    modifier = Modifier.testTag("filters.$tag.$value"),
                ) {
                    Text(stringResource(label(value)))
                }
            }
        }
    }
}

/** The segmented button label. */
private val MotionFilter.label: Int
    get() =
        when (this) {
            MotionFilter.Any -> R.string.filter_any
            MotionFilter.Animated -> R.string.filter_animated
            MotionFilter.Static -> R.string.filter_static
        }

/** The segmented button label. */
private val OverlayFilter.label: Int
    get() =
        when (this) {
            OverlayFilter.Any -> R.string.filter_any
            OverlayFilter.Overlaying -> R.string.filter_overlaying
            OverlayFilter.Regular -> R.string.filter_regular
        }
