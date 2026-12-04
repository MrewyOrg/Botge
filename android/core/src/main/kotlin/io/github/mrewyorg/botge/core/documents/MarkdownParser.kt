package io.github.mrewyorg.botge.core.documents

/** Highest ATX heading level. */
private const val MAX_HEADING_LEVEL = 6

/** Prefixes that start a list item. */
private val bulletMarkers = listOf("- ", "* ")

/** Strong text, code, and links, in the order the parser tries them. */
private val inlineSyntax = Regex("""\*\*(.+?)\*\*|`([^`]+)`|\[([^\]]+)]\(([^)\s]+)\)""")

/**
 * Reads the small Markdown subset Botge's legal documents use: ATX headings, bulleted lists and
 * wrapped paragraphs, with strong text, code and links inside them. Other syntax stays as text.
 * Mirrors the iPhone app's parser so both apps show the same blocks.
 */
public object MarkdownParser {
    /**
     * Splits a document into blocks.
     *
     * @param markdown The document text.
     * @return The blocks in order.
     */
    public fun parse(markdown: String): List<MarkdownBlock> {
        val blocks = mutableListOf<MarkdownBlock>()
        var kind: MarkdownBlock.Kind = MarkdownBlock.Kind.Paragraph
        val lines = mutableListOf<String>()

        fun flush() {
            if (lines.isNotEmpty()) {
                blocks += MarkdownBlock(kind, inline(lines.joinToString(" ")))
            }
            kind = MarkdownBlock.Kind.Paragraph
            lines.clear()
        }
        for (raw in markdown.lineSequence()) {
            val line = raw.trim()
            val heading = heading(line)
            val marker = bulletMarkers.firstOrNull(line::startsWith)
            when {
                line.isEmpty() -> {
                    flush()
                }

                heading != null -> {
                    flush()
                    blocks +=
                        MarkdownBlock(
                            MarkdownBlock.Kind.Heading(heading.first),
                            inline(heading.second),
                        )
                }

                marker != null -> {
                    flush()
                    kind = MarkdownBlock.Kind.Bullet
                    lines += line.removePrefix(marker)
                }

                else -> {
                    lines += line
                }
            }
        }
        flush()
        return blocks
    }

    /**
     * Reads a block's inline formatting.
     *
     * @param text The block's Markdown text.
     * @return The spans in order; plain text where no syntax matches.
     */
    public fun inline(text: String): List<InlineSpan> {
        val spans = mutableListOf<InlineSpan>()
        var start = 0
        for (match in inlineSyntax.findAll(text)) {
            if (match.range.first > start) {
                spans += InlineSpan.Plain(text.substring(start, match.range.first))
            }
            val (strong, code, label, url) = match.destructured
            spans +=
                when {
                    strong.isNotEmpty() -> InlineSpan.Strong(strong)
                    code.isNotEmpty() -> InlineSpan.Code(code)
                    else -> InlineSpan.Link(label, url)
                }
            start = match.range.last + 1
        }
        if (start < text.length) {
            spans += InlineSpan.Plain(text.substring(start))
        }
        return spans
    }

    private fun heading(line: String): Pair<Int, String>? {
        val level = line.takeWhile { it == '#' }.length
        return if (level in 1..MAX_HEADING_LEVEL && line.getOrNull(level) == ' ') {
            level to line.substring(level + 1)
        } else {
            null
        }
    }
}
