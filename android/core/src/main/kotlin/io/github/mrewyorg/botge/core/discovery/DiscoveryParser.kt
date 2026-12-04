package io.github.mrewyorg.botge.core.discovery

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.CatalogEmote
import io.github.mrewyorg.botge.core.emotes.SevenTvId
import kotlinx.serialization.SerializationException
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonElement
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.booleanOrNull
import kotlinx.serialization.json.intOrNull

/**
 * Validates 7TV discovery responses, mirroring the Activity's `parseDiscoveryPage`.
 *
 * The page fails when GraphQL reports errors or the search result is missing. Items fail one by
 * one: an unsafe ID or name, an NSFW, private or unlisted emote, a missing or mistyped field, or
 * no image on 7TV's CDN drops the item. Malformed tags and image entries are skipped.
 */
internal object DiscoveryParser {
    /** The GraphQL search query the Activity sends. */
    const val QUERY: String =
        "query Discover(\$query: String, \$page: Int!, \$perPage: Int!, \$sort: Sort!, " +
            "\$filters: Filters, \$tags: Tags) { emotes { search(query: \$query, page: \$page, " +
            "perPage: \$perPage, sort: \$sort, filters: \$filters, tags: \$tags) { pageCount " +
            "items { id defaultName tags flags { animated nsfw private publicListed " +
            "defaultZeroWidth } images { url } } } } }"

    /** Grid images prefer 2x. */
    private val tileSizes = listOf("2x", "1x", "3x", "4x")

    /** Preview images prefer the largest scale. */
    private val previewSizes = listOf("4x", "3x", "2x", "1x")

    /** Image formats 7TV publishes, in the Activity's order. */
    private val formats = listOf("webp", "avif", "png", "gif")

    /** Longest accepted emote name, in characters. */
    private const val MAX_NAME_LENGTH = 80

    /** Most tags kept per emote. */
    private const val MAX_TAGS = 32

    /**
     * Decodes and validates one page.
     *
     * @param body The response body.
     * @return The accepted emotes and the page count.
     * @throws ApiError.MalformedResponse when GraphQL reports errors or the page is invalid.
     */
    fun page(body: String): DiscoveryPage {
        val root =
            try {
                Json.parseToJsonElement(body) as? JsonObject
            } catch (_: SerializationException) {
                null
            } ?: throw ApiError.MalformedResponse
        if ("errors" in root) {
            throw ApiError.MalformedResponse
        }
        val search = root.child("data")?.child("emotes")?.child("search")
        val pageCount =
            (
                search?.get(
                    "pageCount",
                ) as? JsonPrimitive
            )?.takeIf { !it.isString }?.intOrNull
        val items = search?.get("items") as? JsonArray
        if (pageCount == null || pageCount < 0 || items == null) {
            throw ApiError.MalformedResponse
        }
        return DiscoveryPage(items.mapNotNull(::emote), pageCount)
    }

    /**
     * The emote one search item describes, when it passes every check.
     *
     * @param item One `items` entry.
     * @return The emote without server state, or `null` to skip the item.
     */
    private fun emote(item: JsonElement): CatalogEmote? =
        try {
            accepted(item)
        } catch (_: IllegalArgumentException) {
            null
        }

    /**
     * The emote one search item describes.
     *
     * @param item One `items` entry.
     * @return The emote without server state.
     * @throws IllegalArgumentException when the item fails a check.
     */
    private fun accepted(item: JsonElement): CatalogEmote {
        val fields = requireNotNull(item as? JsonObject)
        val id = requireNotNull(fields.string("id")?.takeIf(SevenTvId::isValid))
        val name = requireNotNull(fields.string("defaultName")?.takeIf(::isAcceptable))
        val flags = requireNotNull(fields.child("flags"))
        require(
            flags.flag("nsfw") == false &&
                flags.flag("private") == false &&
                flags.flag("publicListed") == true,
        )
        val images = requireNotNull(fields["images"] as? JsonArray)
        val urls = images.mapNotNull { (it as? JsonObject)?.string("url") }.toSet()
        val tile = requireNotNull(imagePath(urls, id, tileSizes))
        val tagValues = (fields["tags"] as? JsonArray).orEmpty().mapNotNull { it.stringValue() }
        return CatalogEmote(
            name = name,
            source = CatalogEmote.SEVEN_TV,
            image = tile,
            preview = imagePath(urls, id, previewSizes).takeIf { it != tile },
            isAnimated = requireNotNull(flags.flag("animated")),
            isOverlay = flags.flag("defaultZeroWidth") ?: false,
            tags = tags(tagValues),
            sevenTvId = id,
        )
    }

    /**
     * Whether a provider name is non-blank, short and free of control characters.
     *
     * @param name The provider's default name.
     * @return Whether to accept it.
     */
    fun isAcceptable(name: String): Boolean =
        name.isNotBlank() &&
            name.codePointCount(0, name.length) <= MAX_NAME_LENGTH &&
            name.none(Char::isISOControl)

    /**
     * The catalog path of the first published size, as `/7tv-cdn/emote/ID/2x.webp`.
     *
     * @param urls Image URLs 7TV listed.
     * @param id The emote ID.
     * @param sizes Scales in preference order.
     * @return The path, or `null` when no listed URL is on 7TV's CDN.
     */
    private fun imagePath(
        urls: Set<String>,
        id: String,
        sizes: List<String>,
    ): String? =
        sizes.firstNotNullOfOrNull { size ->
            formats.firstNotNullOfOrNull { format ->
                val path = "/emote/$id/$size.$format"
                "/7tv-cdn$path".takeIf { "https://cdn.7tv.app$path" in urls }
            }
        }

    /**
     * Trimmed, distinct, non-empty tags, at most [MAX_TAGS].
     *
     * @param values Untrusted tag values.
     * @return The tags in their original order.
     */
    fun tags(values: List<String>): List<String> =
        values
            .map(String::trim)
            .filter(String::isNotEmpty)
            .distinct()
            .take(MAX_TAGS)

    private fun JsonObject.child(name: String): JsonObject? = get(name) as? JsonObject

    private fun JsonObject.string(name: String): String? = get(name)?.stringValue()

    private fun JsonObject.flag(name: String): Boolean? =
        (get(name) as? JsonPrimitive)?.takeIf { !it.isString }?.booleanOrNull

    private fun JsonElement.stringValue(): String? =
        (this as? JsonPrimitive)?.let { if (it.isString) it.content else null }
}
