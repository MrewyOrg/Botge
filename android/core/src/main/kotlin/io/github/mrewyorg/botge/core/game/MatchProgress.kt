package io.github.mrewyorg.botge.core.game

/**
 * What the ongoing match notification shows, as the iPhone app's Live Activity does.
 *
 * @property round The current round, from 1.
 * @property rounds Rounds in the match.
 * @property remainingMillis Time left in an open round, or `null` between rounds.
 * @property score The local player's score, or `null` before they join the scoreboard.
 * @property rank The local player's place, or `null` before they join the scoreboard.
 * @property players Players on the scoreboard.
 */
public data class MatchProgress(
    val round: Int,
    val rounds: Int,
    val remainingMillis: Int?,
    val score: Int?,
    val rank: Int?,
    val players: Int,
)

/**
 * The local player's view of a match in progress.
 *
 * @param player The local player's Discord account ID.
 * @return The progress, or `null` when no match is being played.
 */
public fun GameState.progress(player: String?): MatchProgress? {
    if (!phase.isPlaying) {
        return null
    }
    val id = player ?: ""
    return MatchProgress(
        round = round,
        rounds = rounds,
        remainingMillis = remainingMillis?.takeIf { phase == GamePhase.Round },
        score = players.firstOrNull { it.id == id }?.score,
        rank = rank(id),
        players = players.size,
    )
}
