package io.github.mrewyorg.botge.server

import androidx.compose.foundation.layout.heightIn
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.items
import androidx.compose.material3.AlertDialog
import androidx.compose.material3.Checkbox
import androidx.compose.material3.ListItem
import androidx.compose.material3.ListItemDefaults
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.runtime.Composable
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.pluralStringResource
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.unit.dp
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.settings.MAX_ROLES
import io.github.mrewyorg.botge.core.settings.choices

/** Tallest the role list grows before it scrolls. */
private val maxListHeight = 360.dp

/**
 * Chooses the roles whose members may manage emotes; saved roles the server no longer lists stay
 * visible so they can be removed. At the limit, unchosen roles are disabled.
 *
 * @param state What the settings show.
 * @param onToggle Turns a role on or off.
 * @param onDismiss Closes the picker.
 * @param modifier Modifier for the dialog.
 */
@Composable
fun RolePickerDialog(
    state: ServerSettingsUiState,
    onToggle: (String) -> Unit,
    onDismiss: () -> Unit,
    modifier: Modifier = Modifier,
) {
    val chosen = state.drafts.policy.allowedRoleIds
    val limit = pluralStringResource(R.plurals.server_roles_detail, MAX_ROLES, MAX_ROLES)
    val roles = state.policy?.choices(stringResource(R.string.server_unavailable_role)).orEmpty()
    AlertDialog(
        onDismissRequest = onDismiss,
        title = { Text(stringResource(R.string.server_roles_title)) },
        text = {
            if (roles.isEmpty()) {
                Text(stringResource(R.string.server_roles_empty))
            } else {
                LazyColumn(modifier = Modifier.heightIn(max = maxListHeight)) {
                    item { Text(limit) }
                    items(roles, key = { it.id }) { role ->
                        val isChosen = role.id in chosen
                        val isEnabled = isChosen || chosen.size < MAX_ROLES
                        ListItem(
                            leadingContent = {
                                Checkbox(
                                    checked = isChosen,
                                    onCheckedChange = null,
                                    enabled = isEnabled,
                                )
                            },
                            colors = ListItemDefaults.colors(containerColor = Color.Transparent),
                            checked = isChosen,
                            onCheckedChange = { onToggle(role.id) },
                            enabled = isEnabled,
                            modifier = Modifier.testTag("role.${role.id}"),
                        ) {
                            Text(role.name)
                        }
                    }
                }
            }
        },
        confirmButton = {
            TextButton(onClick = onDismiss, modifier = Modifier.testTag("roles.done")) {
                Text(stringResource(R.string.server_done))
            }
        },
        modifier = modifier,
    )
}
