package io.github.mrewyorg.botge.emotes

import android.content.ClipData
import android.content.Intent
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ExperimentalLayoutApi
import androidx.compose.foundation.layout.FlowRow
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.navigationBarsPadding
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.verticalScroll
import androidx.compose.material3.AlertDialog
import androidx.compose.material3.ButtonDefaults
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.FilledTonalButton
import androidx.compose.material3.Icon
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.ModalBottomSheet
import androidx.compose.material3.OutlinedButton
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.saveable.rememberSaveable
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.ClipEntry
import androidx.compose.ui.platform.LocalClipboard
import androidx.compose.ui.platform.LocalContext
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.painterResource
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.text.style.TextAlign
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.api.CatalogEmote
import io.github.mrewyorg.botge.core.emotes.EmoteLink
import io.github.mrewyorg.botge.ui.Metrics
import io.github.mrewyorg.botge.ui.rememberExpandedSheetState
import kotlinx.coroutines.launch

/**
 * A sheet with an emote at preview size, its details and actions.
 *
 * It opens fully expanded and closes on a tap outside it, a swipe down or Back.
 *
 * @param emote The emote.
 * @param guildName The server's name, for the removal warning.
 * @param canAdd Whether to offer adding it to the server.
 * @param canRemove Whether to offer removing it from the server.
 * @param isSaving Whether a change is being saved.
 * @param onAdd Adds the emote.
 * @param onRemove Removes the emote after the user confirms.
 * @param onDismiss Closes the sheet.
 */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun EmotePreviewSheet(
    emote: CatalogEmote,
    guildName: String,
    canAdd: Boolean,
    canRemove: Boolean,
    isSaving: Boolean,
    onAdd: () -> Unit,
    onRemove: () -> Unit,
    onDismiss: () -> Unit,
) {
    val sheetState = rememberExpandedSheetState()
    val scope = rememberCoroutineScope()
    val close: () -> Unit = {
        scope.launch { sheetState.hide() }.invokeOnCompletion { onDismiss() }
    }
    var isConfirmingRemoval by rememberSaveable { mutableStateOf(false) }
    ModalBottomSheet(
        onDismissRequest = onDismiss,
        sheetState = sheetState,
        modifier = Modifier.testTag("preview.sheet"),
    ) {
        PreviewContent(
            emote = emote,
            canAdd = canAdd,
            canRemove = canRemove,
            isSaving = isSaving,
            onAdd = {
                onAdd()
                close()
            },
            onRemove = { isConfirmingRemoval = true },
        )
    }
    if (isConfirmingRemoval) {
        AlertDialog(
            onDismissRequest = { isConfirmingRemoval = false },
            title = { Text(stringResource(R.string.preview_remove_title, emote.name)) },
            text = { Text(stringResource(R.string.preview_remove_detail, guildName)) },
            confirmButton = {
                TextButton(
                    onClick = {
                        isConfirmingRemoval = false
                        onRemove()
                        close()
                    },
                    modifier = Modifier.testTag("preview.confirmRemove"),
                ) {
                    Text(stringResource(R.string.remove))
                }
            },
            dismissButton = {
                TextButton(onClick = { isConfirmingRemoval = false }) {
                    Text(stringResource(R.string.cancel))
                }
            },
        )
    }
}

@Composable
private fun PreviewContent(
    emote: CatalogEmote,
    canAdd: Boolean,
    canRemove: Boolean,
    isSaving: Boolean,
    onAdd: () -> Unit,
    onRemove: () -> Unit,
    modifier: Modifier = Modifier,
) {
    Column(
        modifier =
            modifier
                .fillMaxWidth()
                .verticalScroll(rememberScrollState())
                .padding(horizontal = Metrics.spacing)
                .navigationBarsPadding(),
        horizontalAlignment = Alignment.CenterHorizontally,
        verticalArrangement = Arrangement.spacedBy(Metrics.spacing),
    ) {
        EmoteImage(
            emote = emote,
            isPreview = true,
            modifier = Modifier.size(Metrics.emotePreviewSize).testTag("preview.image"),
            isDecorative = true,
        )
        Text(
            text = emote.name,
            style = MaterialTheme.typography.headlineSmall,
            textAlign = TextAlign.Center,
        )
        Details(emote)
        PreviewActions(emote, canAdd, canRemove, isSaving, onAdd, onRemove)
    }
}

@OptIn(ExperimentalLayoutApi::class)
@Composable
private fun PreviewActions(
    emote: CatalogEmote,
    canAdd: Boolean,
    canRemove: Boolean,
    isSaving: Boolean,
    onAdd: () -> Unit,
    onRemove: () -> Unit,
    modifier: Modifier = Modifier,
) {
    val clipboard = LocalClipboard.current
    val scope = rememberCoroutineScope()
    val link = EmoteLink.url(emote)
    FlowRow(
        horizontalArrangement =
            Arrangement.spacedBy(Metrics.tightSpacing, Alignment.CenterHorizontally),
        verticalArrangement = Arrangement.spacedBy(Metrics.tightSpacing),
        modifier = modifier.fillMaxWidth(),
    ) {
        OutlinedButton(
            onClick = {
                val clip = ClipData.newPlainText(emote.name, emote.name)
                scope.launch { clipboard.setClipEntry(ClipEntry(clip)) }
            },
            modifier = Modifier.testTag("preview.copy"),
        ) {
            ButtonIcon(R.drawable.ic_copy)
            Text(stringResource(R.string.preview_copy_name))
        }
        if (link != null) {
            ShareButton(emote.name, link)
        }
        if (canAdd) {
            FilledTonalButton(
                onClick = onAdd,
                enabled = !isSaving,
                modifier = Modifier.testTag("preview.add"),
            ) {
                ButtonIcon(R.drawable.ic_add)
                Text(stringResource(R.string.preview_add))
            }
        }
        if (canRemove) {
            FilledTonalButton(
                onClick = onRemove,
                enabled = !isSaving,
                colors =
                    ButtonDefaults.filledTonalButtonColors(
                        containerColor = MaterialTheme.colorScheme.errorContainer,
                        contentColor = MaterialTheme.colorScheme.onErrorContainer,
                    ),
                modifier = Modifier.testTag("preview.remove"),
            ) {
                ButtonIcon(R.drawable.ic_delete)
                Text(stringResource(R.string.preview_remove))
            }
        }
    }
}

@Composable
private fun ShareButton(
    name: String,
    link: String,
    modifier: Modifier = Modifier,
) {
    val context = LocalContext.current
    OutlinedButton(
        onClick = {
            val send =
                Intent(Intent.ACTION_SEND)
                    .setType("text/plain")
                    .putExtra(Intent.EXTRA_TEXT, link)
            context.startActivity(Intent.createChooser(send, name))
        },
        modifier = modifier.testTag("preview.share"),
    ) {
        ButtonIcon(R.drawable.ic_share)
        Text(stringResource(R.string.preview_share_link))
    }
}

@Composable
private fun Details(
    emote: CatalogEmote,
    modifier: Modifier = Modifier,
) {
    val kind =
        buildString {
            append(
                stringResource(
                    if (emote.isAnimated) R.string.filter_animated else R.string.filter_static,
                ),
            )
            if (emote.isOverlay) {
                append(" · ")
                append(stringResource(R.string.preview_overlay))
            }
        }
    Column(
        modifier = modifier.fillMaxWidth(),
        verticalArrangement = Arrangement.spacedBy(Metrics.tightSpacing),
    ) {
        Detail(stringResource(R.string.preview_source), emote.source)
        Detail(stringResource(R.string.preview_kind), kind)
        if (emote.tags.isNotEmpty()) {
            Detail(stringResource(R.string.filter_tags), emote.tags.joinToString(", "))
        }
    }
}

@Composable
private fun Detail(
    label: String,
    value: String,
    modifier: Modifier = Modifier,
) {
    Column(modifier = modifier.fillMaxWidth()) {
        Text(
            text = label,
            style = MaterialTheme.typography.labelMedium,
            color = MaterialTheme.colorScheme.onSurfaceVariant,
        )
        Text(text = value, style = MaterialTheme.typography.bodyLarge)
    }
}

@Composable
private fun ButtonIcon(
    icon: Int,
    modifier: Modifier = Modifier,
) {
    Icon(
        painter = painterResource(icon),
        contentDescription = null,
        modifier = modifier.padding(end = Metrics.tightSpacing).size(ButtonDefaults.IconSize),
    )
}
