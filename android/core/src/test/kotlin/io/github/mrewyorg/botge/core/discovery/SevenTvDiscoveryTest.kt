package io.github.mrewyorg.botge.core.discovery

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.emotes.EmoteFilter
import io.github.mrewyorg.botge.core.emotes.MotionFilter
import io.github.mrewyorg.botge.core.emotes.OverlayFilter
import io.github.mrewyorg.botge.core.net.FakeTransport
import io.github.mrewyorg.botge.core.net.text
import kotlinx.coroutines.test.runTest
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SevenTvDiscoveryTest {
    private val transport = FakeTransport()
    private val discovery = SevenTvDiscovery(transport)

    @Test
    fun sendsTheRankingSearchAndFilters() =
        runTest {
            transport.respond(200, page(item()))
            val filter =
                EmoteFilter(
                    query = " pepe ",
                    motion = MotionFilter.Static,
                    overlay = OverlayFilter.Regular,
                    tags = "Cute, ,dance",
                )

            val result = discovery.page(DiscoveryMode.Trending, 3, filter)

            assertEquals(1, result.emotes.size)
            val request = transport.requests.single()
            assertEquals(SevenTvDiscovery.ENDPOINT, request.url)
            assertEquals("POST", request.method)
            val root = Json.parseToJsonElement(request.text).jsonObject
            val variables = root.getValue("variables").jsonObject
            assertEquals(
                """{"query":"pepe","page":3,"perPage":24,""" +
                    """"sort":{"sortBy":"TRENDING_WEEKLY","order":"DESCENDING"},""" +
                    """"filters":{"nsfw":false,"animated":false,"defaultZeroWidth":false},""" +
                    """"tags":{"match":"ALL","tags":["cute","dance"]}}""",
                variables.toString(),
            )
        }

    @Test
    fun leavesUnrestrictedFiltersOut() {
        val body = SevenTvDiscovery.requestBody(DiscoveryMode.Top, 1, EmoteFilter())
        val variables = body["variables"]!!.jsonObject
        assertEquals("""{"nsfw":false}""", variables["filters"].toString())
        assertNull(variables["tags"])
        assertEquals(
            "TOP_ALL_TIME",
            variables["sort"]!!.jsonObject["sortBy"]!!.jsonPrimitive.content,
        )
        assertTrue("query Discover" in body["query"]!!.jsonPrimitive.content)
        val animated =
            SevenTvDiscovery.requestBody(
                DiscoveryMode.Top,
                1,
                EmoteFilter(motion = MotionFilter.Animated, overlay = OverlayFilter.Overlaying),
            )
        assertEquals(
            """{"nsfw":false,"animated":true,"defaultZeroWidth":true}""",
            animated["variables"]!!.jsonObject["filters"].toString(),
        )
    }

    @Test
    fun acceptsSafeItemsAndSkipsUnsafeOnes() =
        runTest {
            transport.respond(
                200,
                page(
                    item(),
                    item(id = "bad"),
                    item(name = " "),
                    item(name = "a".repeat(81)),
                    item(name = "line\nbreak"),
                    item(flags = flags(nsfw = true)),
                    item(flags = flags(private = true)),
                    item(flags = flags(listed = false)),
                    item(flags = """{"nsfw":false,"private":false,"publicListed":true}"""),
                    item(flags = flags(animated = "\"yes\"")),
                    item(images = """[{"url":"https://evil.example/emote/$ID/2x.webp"}]"""),
                    item(images = "{}"),
                    "7",
                    """{"id":"$ID"}""",
                    """{"id":"$ID","defaultName":"NoFlags","images":[]}""",
                    pageCount = 9,
                ),
            )

            val result = discovery.page(DiscoveryMode.Top, 1, EmoteFilter())

            assertEquals(9, result.pageCount)
            val emote = result.emotes.single()
            assertEquals("PepeDance", emote.name)
            assertEquals("7TV", emote.source)
            assertEquals("/7tv-cdn/emote/$ID/2x.webp", emote.image)
            assertEquals("/7tv-cdn/emote/$ID/4x.gif", emote.preview)
            assertTrue(emote.isAnimated)
            assertTrue(emote.isOverlay)
            assertEquals(listOf("pepe", "dance"), emote.tags)
            assertEquals(ID, emote.sevenTvId)
        }

    @Test
    fun fallsBackToOtherSizesAndDropsSamePreview() =
        runTest {
            transport.respond(
                200,
                page(
                    item(
                        images = """[{"url":"https://cdn.7tv.app/emote/$ID/1x.png"},7,{"url":3}]""",
                        flags = flags(animated = "false"),
                        tags = "\"oops\"",
                    ),
                ),
            )

            val emote = discovery.page(DiscoveryMode.Top, 1, EmoteFilter()).emotes.single()

            assertEquals("/7tv-cdn/emote/$ID/1x.png", emote.image)
            assertNull(emote.preview)
            assertFalse(emote.isOverlay)
            assertEquals(emptyList(), emote.tags)
        }

    @Test
    fun limitsAndCleansTags() {
        val values = listOf(" a ", "a", "", "b") + (1..40).map { "t$it" }
        val tags = DiscoveryParser.tags(values)
        assertEquals(32, tags.size)
        assertEquals(listOf("a", "b", "t1"), tags.take(3))
    }

    @Test
    fun rejectsBrokenPages() =
        runTest {
            val broken =
                listOf(
                    "not json",
                    "[]",
                    """{"errors":[{"message":"x"}],"data":null}""",
                    """{"data":{"emotes":{"search":{"items":[]}}}}""",
                    """{"data":{"emotes":{"search":{"pageCount":-1,"items":[]}}}}""",
                    """{"data":{"emotes":{"search":{"pageCount":"2","items":[]}}}}""",
                    """{"data":{"emotes":{"search":{"pageCount":2}}}}""",
                    """{"data":{"emotes":null}}""",
                )
            for (body in broken) {
                transport.respond(200, body)
                assertFailsWith<ApiError.MalformedResponse>(body) {
                    discovery.page(DiscoveryMode.Top, 1, EmoteFilter())
                }
            }
        }

    @Test
    fun reportsNetworkAndStatusFailures() =
        runTest {
            transport.fail()
            transport.respond(502, "")

            assertFailsWith<ApiError.Network> {
                discovery.page(
                    DiscoveryMode.Top,
                    1,
                    EmoteFilter(),
                )
            }
            val unavailable =
                assertFailsWith<ApiError.Unavailable> {
                    discovery.page(DiscoveryMode.Top, 1, EmoteFilter())
                }
            assertEquals(SevenTvDiscovery.UNAVAILABLE, unavailable.explanation)
        }

    private fun flags(
        animated: String = "true",
        nsfw: Boolean = false,
        private: Boolean = false,
        listed: Boolean = true,
    ): String = """{"animated":$animated,"nsfw":$nsfw,"private":$private,"publicListed":$listed}"""

    private fun page(
        vararg items: String,
        pageCount: Int = 1,
    ): String =
        """{"data":{"emotes":{"search":{"pageCount":$pageCount,"items":[${items.joinToString(
            ",",
        )}]}}}}"""

    private fun item(
        id: String = ID,
        name: String = "PepeDance",
        flags: String = flags().replace("}", ""","defaultZeroWidth":true}"""),
        images: String =
            """[{"url":"https://cdn.7tv.app/emote/$id/2x.webp"},""" +
                """{"url":"https://cdn.7tv.app/emote/$id/4x.gif"},{"nope":1}]""",
        tags: String = """[" pepe ","dance","pepe",1]""",
    ): String =
        """{"id":"$id","defaultName":${Json.encodeToString(name)},"tags":$tags,""" +
            """"flags":$flags,"images":$images}"""

    private companion object {
        const val ID = "01ARZ3NDEKTSV4RRFFQ69G5FAV"
    }
}
