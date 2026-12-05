package io.github.mrewyorg.botge.core.game

import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable

/** Where a Guess room is in its match. */
@Serializable
public enum class GamePhase {
    /** The match is over; the scoreboard is final. */
    @SerialName("final")
    Final,

    /** Botge is picking emotes and loading their images. */
    @SerialName("loading")
    Loading,

    /** Waiting for someone to start a match. */
    @SerialName("lobby")
    Lobby,

    /** A short pause before a round; the round image is loading. */
    @SerialName("ready")
    Ready,

    /** The answer is shown before the next round. */
    @SerialName("reveal")
    Reveal,

    /** Players are guessing the emote. */
    @SerialName("round")
    Round,
    ;

    /** Whether a match is running, from loading through the last reveal. */
    public val isPlaying: Boolean
        get() = this != Final && this != Lobby
}
