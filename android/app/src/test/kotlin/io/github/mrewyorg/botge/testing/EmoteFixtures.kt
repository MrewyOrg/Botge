package io.github.mrewyorg.botge.testing

import io.github.mrewyorg.botge.core.api.Catalog
import io.github.mrewyorg.botge.core.api.CatalogEmote
import kotlinx.serialization.json.Json

/** A valid 26-character 7TV ID made from [number]. */
fun sevenTvId(number: Int): String = "01ARZ3NDEKTSV4RRFFQ6" + number.toString().padStart(6, '0')

/** A 7TV catalog emote. */
fun emote(
    number: Int,
    name: String = "Emote$number",
    isAdded: Boolean = false,
    isAnimated: Boolean = number % 2 == 0,
    tags: List<String> = emptyList(),
): CatalogEmote =
    CatalogEmote(
        name = name,
        source = CatalogEmote.SEVEN_TV,
        image = "/7tv-cdn/emote/${sevenTvId(number)}/2x.webp",
        preview = "/7tv-cdn/emote/${sevenTvId(number)}/4x.webp",
        isAnimated = isAnimated,
        tags = tags,
        isAdded = isAdded,
        composeToken = name,
        sevenTvId = sevenTvId(number),
    )

/** The `POST /catalog` body for [emotes]. */
fun catalogJson(
    emotes: List<CatalogEmote>,
    canManage: Boolean = true,
): String =
    Json.encodeToString(
        Catalog.serializer(),
        Catalog(emotes, canManage, canComposeDiscovery = true),
    )

/** A 7TV search page with emotes numbered [numbers]. */
fun discoveryJson(
    numbers: IntRange,
    pageCount: Int,
): String {
    val items =
        numbers.joinToString(",") { number ->
            val id = sevenTvId(number)
            """{"id":"$id","defaultName":"Seven$number","tags":["tag$number"],""" +
                """"flags":{"animated":${number % 2 == 0},"nsfw":false,"private":false,""" +
                """"publicListed":true,"defaultZeroWidth":false},""" +
                """"images":[{"url":"https://cdn.7tv.app/emote/$id/2x.webp"}]}"""
        }
    return """{"data":{"emotes":{"search":{"pageCount":$pageCount,"items":[$items]}}}}"""
}

/** Matches the body of a 7TV request for [page]. */
fun pageBody(page: Int): String = "\"page\":$page,"

/** The page numbers of the 7TV requests this transport received, in order. */
fun FakeTransport.requestedPages(): List<Int> =
    requests.map { request ->
        val body = request.body?.decodeToString().orEmpty()
        val match = Regex(""""page":(\d+),""").find(body)
        match?.groupValues?.get(1)?.toInt() ?: 0
    }
