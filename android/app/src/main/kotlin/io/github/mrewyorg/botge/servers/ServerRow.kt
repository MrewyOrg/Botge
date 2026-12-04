package io.github.mrewyorg.botge.servers

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.shape.CircleShape
import androidx.compose.material3.Icon
import androidx.compose.material3.ListItem
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.painterResource
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.text.style.TextOverflow
import coil3.compose.SubcomposeAsyncImage
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.api.SharedGuild
import io.github.mrewyorg.botge.ui.Metrics

/**
 * One server in the list: its icon or initials, name, role and whether it is selected.
 *
 * @param guild The server.
 * @param isSelected Whether this is the selected server.
 * @param onSelect Selects the server.
 * @param modifier Modifier for the row.
 */
@Composable
fun ServerRow(
    guild: SharedGuild,
    isSelected: Boolean,
    onSelect: () -> Unit,
    modifier: Modifier = Modifier,
) {
    ListItem(
        selected = isSelected,
        onClick = onSelect,
        modifier = modifier.testTag("server.${guild.id}"),
        leadingContent = { ServerIcon(guild) },
        trailingContent =
            if (isSelected) {
                {
                    Icon(
                        painter = painterResource(R.drawable.ic_check),
                        contentDescription = stringResource(R.string.servers_selected),
                        tint = MaterialTheme.colorScheme.primary,
                    )
                }
            } else {
                null
            },
        supportingContent =
            if (guild.isAdministrator) {
                { Text(stringResource(R.string.servers_administrator)) }
            } else {
                null
            },
    ) {
        Text(guild.name, maxLines = 2, overflow = TextOverflow.Ellipsis)
    }
}

@Composable
private fun ServerIcon(
    guild: SharedGuild,
    modifier: Modifier = Modifier,
) {
    val shape = Modifier.size(Metrics.serverIconSize).clip(CircleShape)
    SubcomposeAsyncImage(
        model = guild.iconUrl,
        contentDescription = null,
        modifier = modifier.then(shape),
        loading = { Initials(guild) },
        error = { Initials(guild) },
    )
}

@Composable
private fun Initials(
    guild: SharedGuild,
    modifier: Modifier = Modifier,
) {
    Box(
        modifier =
            modifier
                .size(Metrics.serverIconSize)
                .background(MaterialTheme.colorScheme.secondaryContainer),
        contentAlignment = Alignment.Center,
    ) {
        Text(
            text = guild.initials,
            style = MaterialTheme.typography.labelLarge,
            color = MaterialTheme.colorScheme.onSecondaryContainer,
            maxLines = 1,
        )
    }
}
