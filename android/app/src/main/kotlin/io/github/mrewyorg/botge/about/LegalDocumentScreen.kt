package io.github.mrewyorg.botge.about

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.widthIn
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.itemsIndexed
import androidx.compose.material3.CircularProgressIndicator
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Scaffold
import androidx.compose.material3.Text
import androidx.compose.material3.TopAppBar
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.semantics.heading
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.AnnotatedString
import androidx.compose.ui.text.LinkAnnotation
import androidx.compose.ui.text.SpanStyle
import androidx.compose.ui.text.TextLinkStyles
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.text.buildAnnotatedString
import androidx.compose.ui.text.font.FontFamily
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.style.TextDecoration
import androidx.compose.ui.text.withLink
import androidx.compose.ui.text.withStyle
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.documents.InlineSpan
import io.github.mrewyorg.botge.core.documents.MarkdownBlock
import io.github.mrewyorg.botge.ui.Metrics
import io.github.mrewyorg.botge.ui.Placeholder

/** Keeps lines a readable length on tablets. */
private val readable = Modifier.widthIn(max = Metrics.readableWidth)

/** Heading levels below the title share one style. */
private const val SUBHEADING_LEVEL = 2

/**
 * A legal document, block by block, with working links.
 *
 * @param document The document.
 * @param text Its text, or `null` while it loads.
 * @param onBack Returns to About & legal.
 * @param modifier Modifier for the screen.
 */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun LegalDocumentScreen(
    document: LegalDocument,
    text: LegalText?,
    onBack: () -> Unit,
    modifier: Modifier = Modifier,
) {
    Scaffold(
        modifier = modifier,
        topBar = {
            TopAppBar(
                title = { Text(stringResource(document.title)) },
                navigationIcon = { BackButton(onBack) },
            )
        },
    ) { padding ->
        if (text == null) {
            Placeholder(
                title = stringResource(R.string.about_loading),
                modifier = Modifier.padding(padding).fillMaxSize(),
            ) {
                CircularProgressIndicator()
            }
        } else {
            LazyColumn(
                horizontalAlignment = Alignment.CenterHorizontally,
                verticalArrangement = Arrangement.spacedBy(Metrics.spacing),
                modifier = Modifier.padding(padding).fillMaxSize().testTag("legal.document"),
            ) {
                itemsIndexed(text.blocks) { _, block ->
                    Box(readable.fillMaxWidth().padding(horizontal = Metrics.spacing)) {
                        Block(block)
                    }
                }
            }
        }
    }
}

@Composable
private fun Block(
    block: MarkdownBlock,
    modifier: Modifier = Modifier,
) {
    val typography = MaterialTheme.typography
    when (val kind = block.kind) {
        is MarkdownBlock.Kind.Heading -> {
            val style =
                if (kind.level <=
                    SUBHEADING_LEVEL
                ) {
                    typography.titleLarge
                } else {
                    typography.titleMedium
                }
            Text(
                text = annotated(block),
                style = style,
                modifier = modifier.semantics { heading() },
            )
        }

        MarkdownBlock.Kind.Bullet -> {
            Row(
                horizontalArrangement = Arrangement.spacedBy(Metrics.tightSpacing),
                modifier = modifier,
            ) {
                Text("•", style = typography.bodyLarge)
                Text(annotated(block), style = typography.bodyLarge)
            }
        }

        MarkdownBlock.Kind.Paragraph -> {
            Text(annotated(block), style = typography.bodyLarge, modifier = modifier)
        }
    }
}

/**
 * Turns spans into styled text; links open in the browser.
 *
 * @param block The block.
 * @return The text to show.
 */
@Composable
private fun annotated(block: MarkdownBlock): AnnotatedString {
    val linkStyle =
        TextLinkStyles(
            SpanStyle(
                color = MaterialTheme.colorScheme.primary,
                textDecoration = TextDecoration.Underline,
            ),
        )
    val code = TextStyle(fontFamily = FontFamily.Monospace).toSpanStyle()
    return buildAnnotatedString {
        block.spans.forEach { span ->
            when (span) {
                is InlineSpan.Plain -> {
                    append(span.text)
                }

                is InlineSpan.Strong -> {
                    withStyle(
                        SpanStyle(fontWeight = FontWeight.SemiBold),
                    ) { append(span.text) }
                }

                is InlineSpan.Code -> {
                    withStyle(code) { append(span.text) }
                }

                is InlineSpan.Link -> {
                    withLink(
                        LinkAnnotation.Url(span.url, linkStyle),
                    ) { append(span.text) }
                }
            }
        }
    }
}
