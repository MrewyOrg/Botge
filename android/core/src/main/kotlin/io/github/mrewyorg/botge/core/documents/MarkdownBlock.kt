package io.github.mrewyorg.botge.core.documents

/**
 * One block of a legal document: a heading, a list item or a paragraph.
 *
 * @property kind The block's structural role.
 * @property spans The block's text, with its inline formatting.
 */
public data class MarkdownBlock(
    val kind: Kind,
    val spans: List<InlineSpan>,
) {
    /** A block's structural role. */
    public sealed interface Kind {
        /**
         * A heading.
         *
         * @property level 1 for the title, up to 6.
         */
        public data class Heading(
            val level: Int,
        ) : Kind

        /** An item of a bulleted list. */
        public data object Bullet : Kind

        /** Running text. */
        public data object Paragraph : Kind
    }
}
