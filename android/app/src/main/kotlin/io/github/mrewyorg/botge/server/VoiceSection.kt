package io.github.mrewyorg.botge.server

import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.DropdownMenuItem
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.ExposedDropdownMenu
import androidx.compose.material3.ExposedDropdownMenuAnchorType
import androidx.compose.material3.ExposedDropdownMenuBox
import androidx.compose.material3.ExposedDropdownMenuDefaults
import androidx.compose.material3.OutlinedTextField
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.pluralStringResource
import androidx.compose.ui.res.stringResource
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.settings.MAX_STATUS_BYTES
import io.github.mrewyorg.botge.core.settings.VoiceOptions
import io.github.mrewyorg.botge.core.settings.VoiceSettings
import io.github.mrewyorg.botge.core.settings.choices
import io.github.mrewyorg.botge.core.settings.isStatusValid
import io.github.mrewyorg.botge.ui.Metrics

/**
 * The voice channel Botge stays in and the status it sets there.
 *
 * @param state What the settings show.
 * @param onVoiceChange Replaces the voice draft.
 * @param modifier Modifier for the section.
 */
@Composable
fun VoiceSection(
    state: ServerSettingsUiState,
    onVoiceChange: (VoiceSettings) -> Unit,
    modifier: Modifier = Modifier,
) {
    val draft = state.drafts.voice
    val isValid = draft.isStatusValid
    SettingsSection(
        title = stringResource(R.string.server_voice),
        footer = stringResource(R.string.server_voice_detail),
        modifier = modifier,
    ) {
        ChannelPicker(
            options = state.voice,
            selectedId = draft.channelId,
            onSelect = { onVoiceChange(draft.copy(channelId = it)) },
        )
        SwitchRow(
            title = stringResource(R.string.server_channel_status),
            isChecked = draft.isStatusEnabled,
            onCheckedChange = { onVoiceChange(draft.copy(isStatusEnabled = it)) },
            modifier = Modifier.testTag("server.voice.statusEnabled"),
        )
        OutlinedTextField(
            value = draft.status.orEmpty(),
            onValueChange = { onVoiceChange(draft.copy(status = it)) },
            label = { Text(stringResource(R.string.server_status_text)) },
            placeholder = { Text(stringResource(R.string.server_status_hint)) },
            enabled = draft.isStatusEnabled,
            isError = !isValid,
            supportingText =
                if (isValid) {
                    null
                } else {
                    {
                        FieldError(
                            pluralStringResource(
                                R.plurals.server_status_too_long,
                                MAX_STATUS_BYTES,
                                MAX_STATUS_BYTES,
                            ),
                        )
                    }
                },
            singleLine = true,
            modifier =
                Modifier
                    .fillMaxWidth()
                    .padding(horizontal = Metrics.spacing)
                    .testTag("server.voice.status"),
        )
    }
}

/**
 * Chooses the voice channel, or none.
 *
 * @param options The saved settings and the channels to offer.
 * @param selectedId The chosen channel, or `null` to stay disconnected.
 * @param onSelect Chooses a channel, or `null`.
 * @param modifier Modifier for the field.
 */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
private fun ChannelPicker(
    options: VoiceOptions?,
    selectedId: String?,
    onSelect: (String?) -> Unit,
    modifier: Modifier = Modifier,
) {
    var isExpanded by remember { mutableStateOf(false) }
    val channels = options?.choices(stringResource(R.string.server_unavailable_channel)).orEmpty()
    val none = stringResource(R.string.server_disconnected)
    val selected = channels.firstOrNull { it.id == selectedId }?.name ?: none
    ExposedDropdownMenuBox(
        expanded = isExpanded,
        onExpandedChange = { isExpanded = it },
        modifier = modifier.padding(horizontal = Metrics.spacing),
    ) {
        OutlinedTextField(
            value = selected,
            onValueChange = {},
            readOnly = true,
            singleLine = true,
            label = { Text(stringResource(R.string.server_channel)) },
            trailingIcon = { ExposedDropdownMenuDefaults.TrailingIcon(expanded = isExpanded) },
            modifier =
                Modifier
                    .menuAnchor(ExposedDropdownMenuAnchorType.PrimaryNotEditable)
                    .fillMaxWidth()
                    .testTag("server.voice.channel"),
        )
        ExposedDropdownMenu(expanded = isExpanded, onDismissRequest = { isExpanded = false }) {
            DropdownMenuItem(
                text = { Text(none) },
                onClick = {
                    onSelect(null)
                    isExpanded = false
                },
                modifier = Modifier.testTag("server.channel.none"),
            )
            channels.forEach { channel ->
                DropdownMenuItem(
                    text = { Text(channel.name) },
                    onClick = {
                        onSelect(channel.id)
                        isExpanded = false
                    },
                    modifier = Modifier.testTag("server.channel.${channel.id}"),
                )
            }
        }
    }
}
