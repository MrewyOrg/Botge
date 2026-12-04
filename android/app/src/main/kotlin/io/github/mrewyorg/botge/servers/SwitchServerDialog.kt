package io.github.mrewyorg.botge.servers

import androidx.compose.material3.AlertDialog
import androidx.compose.material3.ButtonDefaults
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.runtime.Composable
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.stringResource
import io.github.mrewyorg.botge.R

/**
 * Asks before switching servers would leave a Guess match or discard unsaved settings, in the
 * iPhone app's words.
 *
 * @param serverName The server shown now.
 * @param isPlayingGuess Whether a match is running there; otherwise its settings are unsaved.
 * @param onSwitch Switches servers.
 * @param onDismiss Keeps the current server.
 * @param modifier Modifier for the dialog.
 */
@Composable
fun SwitchServerDialog(
    serverName: String,
    isPlayingGuess: Boolean,
    onSwitch: () -> Unit,
    onDismiss: () -> Unit,
    modifier: Modifier = Modifier,
) {
    val detail =
        if (isPlayingGuess) R.string.servers_switch_match else R.string.servers_switch_unsaved
    AlertDialog(
        onDismissRequest = onDismiss,
        title = { Text(stringResource(R.string.servers_switch_title)) },
        text = { Text(stringResource(detail, serverName)) },
        confirmButton = {
            TextButton(
                onClick = onSwitch,
                colors =
                    ButtonDefaults.textButtonColors(
                        contentColor = MaterialTheme.colorScheme.error,
                    ),
                modifier = Modifier.testTag("servers.confirmSwitch"),
            ) {
                Text(stringResource(R.string.servers_switch))
            }
        },
        dismissButton = {
            TextButton(onClick = onDismiss, modifier = Modifier.testTag("servers.cancelSwitch")) {
                Text(stringResource(R.string.cancel))
            }
        },
        modifier = modifier.testTag("servers.switchDialog"),
    )
}
