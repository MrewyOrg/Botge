package io.github.mrewyorg.botge.guess

import io.github.mrewyorg.botge.core.api.SharedGuild
import io.github.mrewyorg.botge.core.game.MatchProgress

/** Shows a match in progress outside the app, as the iPhone app's Live Activity does. */
interface GuessNotifier {
    /**
     * Shows or updates a server's match.
     *
     * @param guild The server whose room is playing.
     * @param progress The local player's view of the match.
     */
    fun show(
        guild: SharedGuild,
        progress: MatchProgress,
    )

    /**
     * Removes a server's match, once it ends or the player leaves.
     *
     * @param guildId The server's Discord ID.
     */
    fun cancel(guildId: String)
}
