package io.github.mrewyorg.botge.core.discovery

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.emotes.EmoteFilter
import io.github.mrewyorg.botge.core.emotes.MotionFilter
import io.github.mrewyorg.botge.core.emotes.OverlayFilter
import io.github.mrewyorg.botge.core.net.HttpRequest
import io.github.mrewyorg.botge.core.net.HttpTransport
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.add
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import kotlinx.serialization.json.putJsonArray
import kotlinx.serialization.json.putJsonObject
import java.io.IOException

/**
 * Fetches public 7TV discovery pages and accepts only safe, well-formed entries.
 *
 * Requests go straight from the device to 7TV, as the Activity does outside Discord.
 *
 * @param transport Sends requests to 7TV.
 * @param endpoint The 7TV GraphQL endpoint.
 */
public class SevenTvDiscovery(
    private val transport: HttpTransport,
    private val endpoint: String = ENDPOINT,
) {
    /**
     * Fetches one page of a ranking, filtered on 7TV's side.
     *
     * The filter's search text, motion, overlay and tag terms apply; the added-only filter does
     * not, because every result is a 7TV emote the server may not have.
     *
     * @param mode The ranking.
     * @param page The one-based page number.
     * @param filter The search and filter settings.
     * @return The accepted emotes and the page count.
     * @throws ApiError.Network when 7TV cannot be reached, [ApiError.Unavailable] for an error
     *   status, and [ApiError.MalformedResponse] for an invalid page.
     */
    public suspend fun page(
        mode: DiscoveryMode,
        page: Int,
        filter: EmoteFilter,
    ): DiscoveryPage {
        val request =
            HttpRequest(
                url = endpoint,
                method = "POST",
                headers = mapOf("Accept" to "application/json"),
                body = requestBody(mode, page, filter).toString().toByteArray(),
                contentType = "application/json",
            )
        val response =
            try {
                transport.send(request)
            } catch (_: IOException) {
                throw ApiError.Network
            }
        if (!response.isSuccess) {
            throw ApiError.Unavailable(UNAVAILABLE)
        }
        return DiscoveryParser.page(response.body.decodeToString())
    }

    /** The endpoint and page size. */
    public companion object {
        /** Results per page, matching the Activity. */
        public const val PAGE_SIZE: Int = 24

        /** The 7TV GraphQL endpoint. */
        public const val ENDPOINT: String = "https://7tv.io/v4/gql"

        /** What the app says when 7TV answers with an error status. */
        public const val UNAVAILABLE: String = "7TV is unavailable. Try again shortly."

        /**
         * The GraphQL request body for one page.
         *
         * @param mode The ranking.
         * @param page The one-based page number.
         * @param filter The search and filter settings.
         * @return The JSON body.
         */
        internal fun requestBody(
            mode: DiscoveryMode,
            page: Int,
            filter: EmoteFilter,
        ): JsonObject =
            buildJsonObject {
                put("query", DiscoveryParser.QUERY)
                putJsonObject("variables") {
                    put("query", filter.searchText)
                    put("page", page)
                    put("perPage", PAGE_SIZE)
                    putJsonObject("sort") {
                        put("sortBy", mode.sortKey)
                        put("order", "DESCENDING")
                    }
                    putJsonObject("filters") {
                        put("nsfw", false)
                        if (filter.motion != MotionFilter.Any) {
                            put("animated", filter.motion == MotionFilter.Animated)
                        }
                        if (filter.overlay != OverlayFilter.Any) {
                            put("defaultZeroWidth", filter.overlay == OverlayFilter.Overlaying)
                        }
                    }
                    val terms = filter.tagTerms
                    if (terms.isNotEmpty()) {
                        putJsonObject("tags") {
                            put("match", "ALL")
                            putJsonArray("tags") { terms.forEach { add(it) } }
                        }
                    }
                }
            }
    }
}
