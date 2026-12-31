package io.github.mrewyorg.botge.core.game

/**
 * Snapshot of [GuessSession] state.
 *
 * @property generation Current connection generation.
 * @property isConnected Whether connected and joined.
 * @property room Active or connecting room identifier, if any.
 * @property snapshot Latest room state snapshot, if any.
 * @property userId Signed-in user ID for the active room, if known.
 * @property draft Current draft guess text.
 * @property wasWrong Whether the last guess in the active round was rejected.
 * @property notice Latest terminal notice, if any.
 * @property reconnectAttempt Current automatic reconnect attempt count.
 * @property isPlaying Whether a match is currently running.
 * @property needsLeaveConfirmation Whether leaving now would abandon an active connected match.
 */
public data class GuessSessionSnapshot(
    val generation: Long,
    val isConnected: Boolean,
    val room: String?,
    val snapshot: GameState?,
    val userId: String?,
    val draft: String,
    val wasWrong: Boolean,
    val notice: String?,
    val reconnectAttempt: Int,
    val isPlaying: Boolean,
    val needsLeaveConfirmation: Boolean,
)
