package io.github.mrewyorg.botge.testing

import io.github.mrewyorg.botge.core.api.SharedGuild
import io.github.mrewyorg.botge.core.game.MatchProgress
import io.github.mrewyorg.botge.guess.GuessNotifier

/** Records the match notification instead of posting it. */
class FakeGuessNotifier : GuessNotifier {
    /** The shown match of each server, by server ID. */
    val shown = mutableMapOf<String, MatchProgress>()

    override fun show(
        guild: SharedGuild,
        progress: MatchProgress,
    ) {
        shown[guild.id] = progress
    }

    override fun cancel(guildId: String) {
        shown.remove(guildId)
    }
}
