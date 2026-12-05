package io.github.mrewyorg.botge.server

import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.ListItem
import androidx.compose.material3.ListItemDefaults
import androidx.compose.material3.OutlinedTextField
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.saveable.rememberSaveable
import androidx.compose.runtime.setValue
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.stringResource
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.api.EmotePolicy
import io.github.mrewyorg.botge.core.settings.isSevenTvSetValid
import io.github.mrewyorg.botge.ui.Metrics

/**
 * The 7TV set whose emotes the server uses.
 *
 * @param policy The policy draft.
 * @param onPolicyChange Replaces the policy draft.
 * @param modifier Modifier for the section.
 */
@Composable
fun EmoteSourcesSection(
    policy: EmotePolicy,
    onPolicyChange: (EmotePolicy) -> Unit,
    modifier: Modifier = Modifier,
) {
    val isValid = policy.isSevenTvSetValid
    SettingsSection(
        title = stringResource(R.string.server_sources),
        footer = stringResource(R.string.server_sources_detail),
        modifier = modifier,
    ) {
        OutlinedTextField(
            value = policy.sevenTvSet.orEmpty(),
            onValueChange = { onPolicyChange(policy.copy(sevenTvSet = it)) },
            label = { Text(stringResource(R.string.server_seven_tv_set)) },
            isError = !isValid,
            supportingText =
                if (isValid) {
                    null
                } else {
                    { FieldError(stringResource(R.string.server_set_invalid)) }
                },
            singleLine = true,
            modifier =
                Modifier
                    .fillMaxWidth()
                    .padding(horizontal = Metrics.spacing)
                    .testTag("server.sources.sevenTv"),
        )
    }
}

/**
 * Who besides administrators may add and remove emotes.
 *
 * @param state What the settings show.
 * @param actions What the settings can ask for.
 * @param modifier Modifier for the section.
 */
@Composable
fun EmoteManagersSection(
    state: ServerSettingsUiState,
    actions: ServerSettingsActions,
    modifier: Modifier = Modifier,
) {
    val policy = state.drafts.policy
    var showsRoles by rememberSaveable { mutableStateOf(false) }
    SettingsSection(
        title = stringResource(R.string.server_managers),
        footer = stringResource(R.string.server_managers_detail),
        modifier = modifier,
    ) {
        SwitchRow(
            title = stringResource(R.string.server_everyone),
            isChecked = policy.allowsEveryone,
            onCheckedChange = { actions.onPolicyChange(policy.copy(allowsEveryone = it)) },
            modifier = Modifier.testTag("server.managers.everyone"),
        )
        ListItem(
            trailingContent = { Text(policy.allowedRoleIds.size.toString()) },
            colors = ListItemDefaults.colors(containerColor = Color.Transparent),
            onClick = { showsRoles = true },
            modifier = Modifier.testTag("server.managers.roles"),
        ) {
            Text(stringResource(R.string.server_roles))
        }
    }
    if (showsRoles) {
        RolePickerDialog(
            state = state,
            onToggle = actions.onToggleRole,
            onDismiss = { showsRoles = false },
        )
    }
}
