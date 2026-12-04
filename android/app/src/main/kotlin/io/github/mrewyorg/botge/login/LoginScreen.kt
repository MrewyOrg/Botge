package io.github.mrewyorg.botge.login

import androidx.compose.foundation.Image
import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.safeDrawingPadding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.widthIn
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.foundation.verticalScroll
import androidx.compose.material3.Button
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.colorResource
import androidx.compose.ui.res.painterResource
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.semantics.LiveRegionMode
import androidx.compose.ui.semantics.liveRegion
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.style.TextAlign
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.ui.Metrics

/**
 * The signed-out screen: Botge's logo, a short description and the Discord login button.
 *
 * @param state What to show.
 * @param isAdvancedProtectionOn Whether to say that the login page may load slowly.
 * @param onContinue Starts a login.
 * @param modifier Modifier for the screen.
 */
@Composable
fun LoginScreen(
    state: LoginUiState,
    isAdvancedProtectionOn: Boolean,
    onContinue: () -> Unit,
    modifier: Modifier = Modifier,
) {
    Surface(modifier = modifier.fillMaxSize()) {
        Box(
            modifier =
                Modifier
                    .safeDrawingPadding()
                    .verticalScroll(rememberScrollState())
                    .padding(Metrics.spacing),
            contentAlignment = Alignment.Center,
        ) {
            Column(
                modifier = Modifier.widthIn(max = Metrics.loginWidth).fillMaxWidth(),
                horizontalAlignment = Alignment.CenterHorizontally,
                verticalArrangement = Arrangement.spacedBy(Metrics.spacing),
            ) {
                Spacer(Modifier.size(Metrics.logoSize))
                LoginHeader()
                Spacer(Modifier.size(Metrics.spacing))
                LoginActions(state, isAdvancedProtectionOn, onContinue)
            }
        }
    }
}

@Composable
private fun LoginActions(
    state: LoginUiState,
    isAdvancedProtectionOn: Boolean,
    onContinue: () -> Unit,
    modifier: Modifier = Modifier,
) {
    Column(
        modifier = modifier,
        horizontalAlignment = Alignment.CenterHorizontally,
        verticalArrangement = Arrangement.spacedBy(Metrics.spacing),
    ) {
        state.error?.let { error -> LoginErrorText(error.userMessage) }
        Button(
            onClick = onContinue,
            enabled = !state.isSigningIn,
            modifier = Modifier.fillMaxWidth().testTag("login.discord"),
        ) {
            val title =
                when {
                    state.isSigningIn -> R.string.login_signing_in
                    state.error?.isRetryable == true -> R.string.try_again
                    else -> R.string.login_continue
                }
            Text(stringResource(title))
        }
        FootnoteText(stringResource(R.string.login_privacy))
        if (isAdvancedProtectionOn) {
            FootnoteText(
                text = stringResource(R.string.login_advanced_protection),
                modifier = Modifier.testTag("login.advancedProtection"),
            )
        }
    }
}

@Composable
private fun LoginHeader(modifier: Modifier = Modifier) {
    Column(
        modifier = modifier,
        horizontalAlignment = Alignment.CenterHorizontally,
        verticalArrangement = Arrangement.spacedBy(Metrics.tightSpacing),
    ) {
        Image(
            painter = painterResource(R.drawable.ic_launcher_foreground),
            contentDescription = null,
            modifier =
                Modifier
                    .size(Metrics.logoSize)
                    .clip(RoundedCornerShape(Metrics.logoCornerRadius))
                    .background(colorResource(R.color.ic_launcher_background)),
        )
        Text(
            text = stringResource(R.string.app_name),
            style = MaterialTheme.typography.displaySmall,
        )
        Text(
            text = stringResource(R.string.login_tagline),
            style = MaterialTheme.typography.bodyLarge,
            color = MaterialTheme.colorScheme.onSurfaceVariant,
            textAlign = TextAlign.Center,
        )
    }
}

@Composable
private fun LoginErrorText(
    text: String,
    modifier: Modifier = Modifier,
) {
    Row(modifier = modifier.testTag("login.error")) {
        Text(
            text = text,
            style = MaterialTheme.typography.bodyMedium,
            color = MaterialTheme.colorScheme.error,
            textAlign = TextAlign.Center,
            modifier =
                Modifier
                    .fillMaxWidth()
                    .semantics { liveRegion = LiveRegionMode.Polite },
        )
    }
}

@Composable
private fun FootnoteText(
    text: String,
    modifier: Modifier = Modifier,
) {
    Text(
        text = text,
        style = MaterialTheme.typography.bodySmall,
        color = MaterialTheme.colorScheme.onSurfaceVariant,
        textAlign = TextAlign.Center,
        modifier = modifier,
    )
}
