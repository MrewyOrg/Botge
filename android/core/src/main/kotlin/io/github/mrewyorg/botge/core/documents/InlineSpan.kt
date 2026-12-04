package io.github.mrewyorg.botge.core.documents

/** A run of text inside a block, with its formatting. */
public sealed interface InlineSpan {
    /** The text shown. */
    public val text: String

    /**
     * Plain text.
     *
     * @property text The text.
     */
    public data class Plain(
        override val text: String,
    ) : InlineSpan

    /**
     * Strong text, written `**like this**`.
     *
     * @property text The text.
     */
    public data class Strong(
        override val text: String,
    ) : InlineSpan

    /**
     * Code, written in backticks.
     *
     * @property text The text.
     */
    public data class Code(
        override val text: String,
    ) : InlineSpan

    /**
     * A link, written `[text](url)`.
     *
     * @property text The link text.
     * @property url Where the link goes.
     */
    public data class Link(
        override val text: String,
        val url: String,
    ) : InlineSpan
}
