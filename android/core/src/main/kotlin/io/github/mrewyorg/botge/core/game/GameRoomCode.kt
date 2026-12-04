package io.github.mrewyorg.botge.core.game

import java.security.SecureRandom
import kotlin.random.Random
import kotlin.random.asKotlinRandom

/**
 * A Guess room that app players share by code.
 *
 * App rooms use the instance ID `app-<code>`, so they never meet a Discord Activity room. Codes use
 * letters and digits that are hard to confuse; typed codes ignore case and an `app-` prefix.
 *
 * @property code The code people type and share, such as `K7QF2M`.
 */
@ConsistentCopyVisibility
public data class GameRoomCode private constructor(
    val code: String,
) {
    /** The room's instance ID on the server. */
    val instanceId: String
        get() = PREFIX + code

    /** Parsing and generating codes. */
    public companion object {
        /** Characters in a generated code. */
        public const val LENGTH: Int = 6

        /** The instance ID prefix of app rooms. */
        private const val PREFIX = "app-"

        /** Longest code accepted when typed. */
        private const val MAX_LENGTH = 32

        /** Characters a generated code uses: no `0`, `O`, `1`, `I` or `L`. */
        private val alphabet = ('2'..'9') + ('A'..'Z').filter { it !in "ILO" }

        /**
         * Parses a typed or shared code.
         *
         * @param text The code, optionally with the `app-` prefix, in any case.
         * @return The room, or `null` when the text is not a code.
         */
        public fun parse(text: String): GameRoomCode? {
            val typed = text.trim().uppercase().removePrefix(PREFIX.uppercase())
            val isCode = typed.all { it in 'A'..'Z' || it in '0'..'9' }
            return if (typed.length in 1..MAX_LENGTH && isCode) GameRoomCode(typed) else null
        }

        /**
         * Creates a new random room.
         *
         * @param random The source of randomness; secure by default, since a code admits players.
         * @return A room code of [LENGTH] characters.
         */
        public fun random(random: Random = SecureRandom().asKotlinRandom()): GameRoomCode =
            GameRoomCode(String(CharArray(LENGTH) { alphabet.random(random) }))
    }
}
