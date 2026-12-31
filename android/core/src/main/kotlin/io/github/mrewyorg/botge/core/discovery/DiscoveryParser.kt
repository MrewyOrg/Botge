package io.github.mrewyorg.botge.core.discovery

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.internal.toCore
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonPrimitive
import uniffi.botge_client_uniffi.BotgeCoreException
import uniffi.botge_client_uniffi.CdnOrigin
import uniffi.botge_client_uniffi.parseEmoteTags
import uniffi.botge_client_uniffi.parseSeventvPage

/**
 * Validates 7TV discovery responses, mirroring the Activity's `parseDiscoveryPage`.
 *
 * The page fails when GraphQL reports errors or the search result is missing. Items fail one by
 * one: an unsafe ID or name, an NSFW, private or unlisted emote, a missing or mistyped field, or
 * no image on 7TV's CDN drops the item. Malformed tags and image entries are skipped.
 */
internal object DiscoveryParser {
    /**
     * Decodes and validates one page.
     *
     * @param body The response body.
     * @return The accepted emotes and the page count.
     * @throws ApiError.MalformedResponse when GraphQL reports errors or the page is invalid.
     */
    fun page(body: String): DiscoveryPage =
        try {
            parseSeventvPage(body, CdnOrigin.RELATIVE_PROXY).toCore()
        } catch (_: BotgeCoreException) {
            throw ApiError.MalformedResponse
        }

    /**
     * Trimmed, distinct, non-empty tags, at most 32.
     *
     * @param values Untrusted tag values.
     * @return The tags in their original order.
     */
    fun tags(values: List<String>): List<String> =
        parseEmoteTags(JsonArray(values.map(::JsonPrimitive)).toString())
}
