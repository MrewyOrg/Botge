package io.github.mrewyorg.botge.core.parity

import kotlinx.serialization.json.Json
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonElement
import kotlinx.serialization.json.JsonNull
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.boolean
import kotlinx.serialization.json.double
import kotlinx.serialization.json.int
import kotlinx.serialization.json.jsonArray
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.long
import java.nio.file.Files
import java.nio.file.Path

internal object ParityFixtures {
    fun loadObject(relativePath: String): JsonObject =
        Json.parseToJsonElement(loadText(relativePath)).jsonObject

    fun loadText(relativePath: String): String {
        var directory = Path.of("").toAbsolutePath()
        while (!Files.isRegularFile(directory.resolve("Cargo.toml"))) {
            directory = directory.parent ?: error("Cargo.toml was not found above $directory")
        }
        return Files.readString(directory.resolve("tests/fixtures/$relativePath"))
    }
}

internal fun JsonObject.str(key: String): String = getValue(key).jsonPrimitive.content

internal fun JsonObject.optStr(key: String): String? =
    (get(key) as? JsonPrimitive)?.takeUnless { it is JsonNull }?.content

internal fun JsonObject.bool(key: String): Boolean = getValue(key).jsonPrimitive.boolean

internal fun JsonObject.int(key: String): Int = getValue(key).jsonPrimitive.int

internal fun JsonObject.long(key: String): Long = getValue(key).jsonPrimitive.long

internal fun JsonObject.double(key: String): Double = getValue(key).jsonPrimitive.double

internal fun JsonObject.arr(key: String): JsonArray = getValue(key).jsonArray

internal fun JsonObject.obj(key: String): JsonObject = getValue(key).jsonObject

internal fun JsonElement.asOptObject(): JsonObject? = this as? JsonObject
