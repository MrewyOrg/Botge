package io.github.mrewyorg.botge.about

import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.widthIn
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.verticalScroll
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.ListItem
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Scaffold
import androidx.compose.material3.Text
import androidx.compose.material3.TopAppBar
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.LocalUriHandler
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.painterResource
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.semantics.heading
import androidx.compose.ui.semantics.semantics
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.ui.Metrics

/** Botge's source repository. */
private const val SOURCE_URL = "https://github.com/MrewyOrg/Botge"

/** Keeps the list a readable width on tablets. */
private val readable = Modifier.widthIn(max = Metrics.readableWidth)

/**
 * The version, the legal documents and the source link, as in the iPhone app's About & Legal.
 *
 * @param version The version and build, such as `0.1.0 (1)`.
 * @param onOpen Opens a legal document.
 * @param onBack Returns to the server list.
 * @param modifier Modifier for the screen.
 */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun AboutScreen(
    version: String,
    onOpen: (LegalDocument) -> Unit,
    onBack: () -> Unit,
    modifier: Modifier = Modifier,
) {
    Scaffold(
        modifier = modifier,
        topBar = {
            TopAppBar(
                title = { Text(stringResource(R.string.about_title)) },
                navigationIcon = { BackButton(onBack) },
            )
        },
    ) { padding ->
        val scrolling = Modifier.padding(padding).fillMaxSize()
        Box(
            contentAlignment = Alignment.TopCenter,
            modifier = scrolling.verticalScroll(rememberScrollState()),
        ) {
            AboutList(version, onOpen)
        }
    }
}

/**
 * The version, the documents and the source link.
 *
 * @param version The version and build.
 * @param onOpen Opens a legal document.
 */
@Composable
private fun AboutList(
    version: String,
    onOpen: (LegalDocument) -> Unit,
) {
    val uriHandler = LocalUriHandler.current
    Column(modifier = readable.fillMaxWidth()) {
        ListItem(
            supportingContent = { Text(version) },
            modifier = Modifier.testTag("about.version"),
        ) {
            Text(stringResource(R.string.about_version))
        }
        SectionTitle(stringResource(R.string.about_legal))
        LegalDocument.entries.forEach { document ->
            ListItem(
                onClick = { onOpen(document) },
                modifier = Modifier.testTag("about.$document"),
            ) {
                Text(stringResource(document.title))
            }
        }
        ListItem(
            onClick = { uriHandler.openUri(SOURCE_URL) },
            leadingContent = {
                Icon(
                    painterResource(R.drawable.ic_code),
                    contentDescription = null,
                )
            },
            modifier = Modifier.testTag("about.source"),
        ) {
            Text(stringResource(R.string.about_source))
        }
    }
}

/**
 * The top bar's back button.
 *
 * @param onBack Goes back.
 * @param modifier Modifier for the button.
 */
@Composable
fun BackButton(
    onBack: () -> Unit,
    modifier: Modifier = Modifier,
) {
    IconButton(onClick = onBack, modifier = modifier.testTag("about.back")) {
        Icon(
            painterResource(R.drawable.ic_arrow_back),
            contentDescription = stringResource(R.string.back),
        )
    }
}

@Composable
private fun SectionTitle(
    text: String,
    modifier: Modifier = Modifier,
) {
    Text(
        text = text,
        style = MaterialTheme.typography.titleSmall,
        color = MaterialTheme.colorScheme.primary,
        modifier =
            modifier
                .padding(horizontal = Metrics.spacing, vertical = Metrics.tightSpacing)
                .semantics { heading() },
    )
}
