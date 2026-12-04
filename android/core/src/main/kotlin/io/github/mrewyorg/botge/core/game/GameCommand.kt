package io.github.mrewyorg.botge.core.game

/** Longest guess the server checks, in UTF-8 bytes. */
public const val MAX_GUESS_BYTES: Int = 200

/** A message the local player sends to a Guess room. */
public sealed interface GameCommand {
    /**
     * Guesses the current emote's name.
     *
     * @property text The guess.
     */
    public data class Guess(
        val text: String,
    ) : GameCommand

    /** Starts a match; ignored while one is running. */
    public data object Start : GameCommand
}
