package io.github.mrewyorg.botge.core.discovery

import kotlinx.serialization.json.Json
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonElement
import kotlinx.serialization.json.JsonNull
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.nio.file.Files
import java.nio.file.Path
import kotlin.test.Test
import kotlin.test.assertEquals

/** Parses the 7TV discovery fixture that the Activity, iOS and Windows clients parse too. */
class DiscoveryFixtureTest {
    @Test
    fun parsesTheSharedDiscoveryFixture() {
        val page = DiscoveryParser.page(text("seventv-page"))
        val actual =
            buildJsonObject {
                put("pageCount", page.pageCount)
                put(
                    "emotes",
                    JsonArray(
                        page.emotes.map { emote ->
                            buildJsonObject {
                                put("id", emote.sevenTvId)
                                put("name", emote.name)
                                put("image", emote.image)
                                put("preview", emote.preview?.let(::JsonPrimitive) ?: JsonNull)
                                put("animated", emote.isAnimated)
                                put("overlay", emote.isOverlay)
                                put("tags", JsonArray(emote.tags.map(::JsonPrimitive)))
                            }
                        },
                    ),
                )
            }
        assertEquals(expected(), actual)
    }

    private fun expected(): JsonElement = Json.parseToJsonElement(text("seventv-page.expected"))

    private companion object {
        fun text(name: String): String {
            var directory = Path.of("").toAbsolutePath()
            while (!Files.isRegularFile(directory.resolve("Cargo.toml"))) {
                directory = directory.parent ?: error("Cargo.toml was not found above $directory")
            }
            return Files.readString(directory.resolve("tests/fixtures/discovery/$name.json"))
        }
    }
}
