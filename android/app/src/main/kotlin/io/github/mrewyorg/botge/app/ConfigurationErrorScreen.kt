package io.github.mrewyorg.botge.app

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.safeDrawingPadding
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.text.style.TextAlign
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.config.ConfigurationError
import io.github.mrewyorg.botge.ui.Metrics

/**
 * Explains which deployment value a developer build is missing.
 *
 * @param error What is missing or malformed.
 * @param modifier Modifier for the screen.
 */
@Composable
fun ConfigurationErrorScreen(
    error: ConfigurationError,
    modifier: Modifier = Modifier,
) {
    val detail =
        when (error) {
            ConfigurationError.MissingApiBaseUrl -> R.string.config_missing_url
            ConfigurationError.InvalidApiBaseUrl -> R.string.config_invalid_url
            ConfigurationError.MissingApplicationId -> R.string.config_missing_id
            ConfigurationError.InvalidApplicationId -> R.string.config_invalid_id
        }
    Surface(modifier = modifier.fillMaxSize()) {
        Column(
            modifier =
                Modifier
                    .safeDrawingPadding()
                    .padding(Metrics.spacing)
                    .testTag("config.error"),
            horizontalAlignment = Alignment.CenterHorizontally,
            verticalArrangement = Arrangement.spacedBy(Metrics.spacing, Alignment.CenterVertically),
        ) {
            Text(
                text = stringResource(R.string.config_title),
                style = MaterialTheme.typography.titleLarge,
                textAlign = TextAlign.Center,
            )
            Text(
                text = stringResource(detail),
                style = MaterialTheme.typography.bodyMedium,
                color = MaterialTheme.colorScheme.onSurfaceVariant,
                textAlign = TextAlign.Center,
            )
        }
    }
}
