package io.github.mrewyorg.botge.core.discovery

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.emotes.EmoteFilter
import io.github.mrewyorg.botge.core.internal.toFfi
import io.github.mrewyorg.botge.core.net.HttpRequest
import io.github.mrewyorg.botge.core.net.HttpTransport
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.JsonElement
import kotlinx.serialization.json.JsonNull
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.jsonObject
import uniffi.botge_client_uniffi.buildDiscoveryRequest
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

        private const val KEY_QUERY = "query"
        private const val KEY_VARIABLES = "variables"
        private const val KEY_FILTERS = "filters"
        private const val KEY_TAGS = "tags"
        private val SORT_KEYS = listOf("sortBy", "order")
        private val FILTER_KEYS = listOf("nsfw", "animated", "defaultZeroWidth")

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
        ): JsonObject {
            val lowered = filter.copy(tags = filter.tags.lowercase())
            val raw = buildDiscoveryRequest(mode.toFfi(), page.toUInt(), lowered.toFfi())
            val root = Json.parseToJsonElement(raw).jsonObject
            val variables = root.getValue(KEY_VARIABLES).jsonObject
            val orderedSort = orderedObject(variables.getValue("sort").jsonObject, SORT_KEYS)
            val orderedFilters =
                orderedObject(variables.getValue(KEY_FILTERS).jsonObject, FILTER_KEYS)
            val rebuiltVariables =
                linkedMapOf(
                    KEY_QUERY to variables.getValue(KEY_QUERY),
                    "page" to variables.getValue("page"),
                    "perPage" to variables.getValue("perPage"),
                    "sort" to orderedSort,
                    KEY_FILTERS to orderedFilters,
                ).apply {
                    val tags = variables[KEY_TAGS]
                    if (tags != null && tags !is JsonNull) {
                        put(KEY_TAGS, tags)
                    }
                }
            return JsonObject(
                linkedMapOf(
                    KEY_QUERY to root.getValue(KEY_QUERY),
                    KEY_VARIABLES to JsonObject(rebuiltVariables),
                ),
            )
        }

        private fun orderedObject(
            source: JsonObject,
            keys: List<String>,
        ): JsonObject {
            val map = linkedMapOf<String, JsonElement>()
            for (key in keys) {
                val value = source[key]
                if (value != null && value !is JsonNull) {
                    map[key] = value
                }
            }
            return JsonObject(map)
        }
    }
}
