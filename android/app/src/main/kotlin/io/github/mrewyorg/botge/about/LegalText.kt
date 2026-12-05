package io.github.mrewyorg.botge.about

import io.github.mrewyorg.botge.core.documents.MarkdownBlock

/**
 * A loaded legal document.
 *
 * @property blocks Its blocks, without the title.
 */
data class LegalText(
    val blocks: List<MarkdownBlock>,
)
