package io.github.mrewyorg.botge.core.game

/** A message from a Guess room. */
public sealed interface GameMessage {
    /**
     * The room refused the connection.
     *
     * @property message Why.
     */
    public data class Error(
        val message: String,
    ) : GameMessage

    /**
     * The room changed.
     *
     * @property state The new state.
     */
    public data class State(
        val state: GameState,
    ) : GameMessage

    /** The local player's last guess was wrong. */
    public data object Wrong : GameMessage
}
