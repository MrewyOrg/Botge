package io.github.mrewyorg.botge.server

import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ColumnScope
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.ListItem
import androidx.compose.material3.ListItemDefaults
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Switch
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import io.github.mrewyorg.botge.ui.Metrics

/**
 * A titled group of settings with an explanation below it.
 *
 * @param title The group's title.
 * @param modifier Modifier for the group.
 * @param footer A sentence below the settings.
 * @param isFooterError Whether the footer reports a problem.
 * @param content The settings.
 */
@Composable
fun SettingsSection(
    title: String,
    modifier: Modifier = Modifier,
    footer: String? = null,
    isFooterError: Boolean = false,
    content: @Composable ColumnScope.() -> Unit,
) {
    Column(modifier = modifier.padding(vertical = Metrics.tightSpacing)) {
        Text(
            text = title,
            style = MaterialTheme.typography.titleSmall,
            color = MaterialTheme.colorScheme.primary,
            modifier =
                Modifier.padding(
                    horizontal = Metrics.spacing,
                    vertical = Metrics.tightSpacing,
                ),
        )
        content()
        val colors = MaterialTheme.colorScheme
        footer?.let {
            Text(
                text = it,
                style = MaterialTheme.typography.bodySmall,
                color = if (isFooterError) colors.error else colors.onSurfaceVariant,
                modifier =
                    Modifier.padding(
                        horizontal = Metrics.spacing,
                        vertical = Metrics.tightSpacing,
                    ),
            )
        }
    }
}

/**
 * A setting that turns on or off when tapped anywhere on the row.
 *
 * @param title The setting.
 * @param isChecked Whether it is on.
 * @param onCheckedChange Turns it on or off.
 * @param modifier Modifier for the row.
 * @param isEnabled Whether it can change now.
 */
@Composable
fun SwitchRow(
    title: String,
    isChecked: Boolean,
    onCheckedChange: (Boolean) -> Unit,
    modifier: Modifier = Modifier,
    isEnabled: Boolean = true,
) {
    ListItem(
        checked = isChecked,
        onCheckedChange = onCheckedChange,
        enabled = isEnabled,
        trailingContent = {
            Switch(
                checked = isChecked,
                onCheckedChange = null,
                enabled = isEnabled,
            )
        },
        colors =
            ListItemDefaults.colors(
                containerColor = Color.Transparent,
                selectedContainerColor = Color.Transparent,
            ),
        modifier = modifier,
    ) {
        Text(title)
    }
}
