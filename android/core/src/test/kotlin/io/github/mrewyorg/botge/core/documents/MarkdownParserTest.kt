package io.github.mrewyorg.botge.core.documents

import io.github.mrewyorg.botge.core.documents.InlineSpan.Code
import io.github.mrewyorg.botge.core.documents.InlineSpan.Link
import io.github.mrewyorg.botge.core.documents.InlineSpan.Plain
import io.github.mrewyorg.botge.core.documents.InlineSpan.Strong
import kotlin.test.Test
import kotlin.test.assertEquals

class MarkdownParserTest {
    @Test
    fun readsHeadingsBulletsAndWrappedParagraphs() {
        val markdown =
            listOf(
                "# Title",
                "",
                "First line",
                "continues here.",
                "- **Discord** signs you in,",
                "  on two lines.",
                "* Second item",
                "####### Not a heading",
                "#Nor this",
            ).joinToString("\n")

        val blocks = MarkdownParser.parse(markdown)

        assertEquals(
            listOf(
                MarkdownBlock(MarkdownBlock.Kind.Heading(1), listOf(Plain("Title"))),
                MarkdownBlock(
                    MarkdownBlock.Kind.Paragraph,
                    listOf(Plain("First line continues here.")),
                ),
                MarkdownBlock(
                    MarkdownBlock.Kind.Bullet,
                    listOf(Strong("Discord"), Plain(" signs you in, on two lines.")),
                ),
                MarkdownBlock(
                    MarkdownBlock.Kind.Bullet,
                    listOf(Plain("Second item ####### Not a heading #Nor this")),
                ),
            ),
            blocks,
        )
    }

    @Test
    fun readsLinksCodeAndLeavesOtherSyntax() {
        assertEquals(
            listOf(
                Plain("Ask for "),
                Code("identify"),
                Plain(", see "),
                Link("privacy", "https://discord.com/privacy"),
                Plain(" [not a link] *emphasis*."),
            ),
            MarkdownParser.inline(
                "Ask for `identify`, see [privacy](https://discord.com/privacy)" +
                    " [not a link] *emphasis*.",
            ),
        )
        assertEquals(emptyList(), MarkdownParser.parse("\n\n"))
        assertEquals("x", Plain("x").text)
    }
}
