package io.github.mrewyorg.botge.core.game

import kotlinx.serialization.json.Json
import kotlinx.serialization.json.jsonArray
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import java.nio.file.Files
import java.nio.file.Path
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

/** Checks the guess-limit cases that the Activity, iOS, Windows and the server check too. */
class GuessLimitFixtureTest {
    @Test
    fun limitsGuessesLikeTheSharedFixture() {
        val cases =
            Json
                .parseToJsonElement(fixture())
                .jsonObject
                .getValue("cases")
                .jsonArray
        assertTrue(cases.isNotEmpty())
        for (case in cases) {
            val fields = case.jsonObject.mapValues { it.value.jsonPrimitive.content }
            val isRound = fields.getValue("phase") == "round"
            val phase = if (isRound) GamePhase.Round else GamePhase.Reveal
            val state = GameState(phase, hint = fields.getValue("hint"))
            assertEquals(
                fields.getValue("expected"),
                state.limitedGuess(fields.getValue("text")),
                fields.getValue("about"),
            )
        }
    }

    private companion object {
        fun fixture(): String {
            var directory = Path.of("").toAbsolutePath()
            while (!Files.isRegularFile(directory.resolve("Cargo.toml"))) {
                directory = directory.parent ?: error("Cargo.toml was not found above $directory")
            }
            return Files.readString(directory.resolve("tests/fixtures/game/guess-limit.json"))
        }
    }
}
