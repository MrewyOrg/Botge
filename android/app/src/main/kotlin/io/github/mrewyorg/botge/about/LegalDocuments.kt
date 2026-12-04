package io.github.mrewyorg.botge.about

import android.content.res.AssetManager
import io.github.mrewyorg.botge.core.documents.MarkdownBlock
import io.github.mrewyorg.botge.core.documents.MarkdownParser
import kotlinx.coroutines.CoroutineDispatcher
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.withContext

/**
 * Reads the bundled legal documents off the main thread.
 *
 * @param assets The app's assets.
 * @param dispatcher Where the files are read.
 */
class LegalDocuments(
    private val assets: AssetManager,
    private val dispatcher: CoroutineDispatcher = Dispatchers.IO,
) {
    /**
     * Reads and parses a document; a title line is dropped because the screen shows it.
     *
     * @param document The document.
     * @return Its text.
     */
    suspend fun read(document: LegalDocument): LegalText =
        withContext(dispatcher) {
            val text = assets.open(document.asset).bufferedReader().use { it.readText() }
            LegalText(
                MarkdownParser.parse(text).dropWhile {
                    it.kind ==
                        MarkdownBlock.Kind.Heading(1)
                },
            )
        }
}
