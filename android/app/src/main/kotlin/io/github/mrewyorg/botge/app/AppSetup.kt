package io.github.mrewyorg.botge.app

import io.github.mrewyorg.botge.core.api.BotgeApi
import io.github.mrewyorg.botge.core.auth.AuthSession
import io.github.mrewyorg.botge.core.auth.DiscordOAuth
import io.github.mrewyorg.botge.core.config.ConfigurationError
import io.github.mrewyorg.botge.core.discovery.SevenTvDiscovery
import io.github.mrewyorg.botge.core.game.GameClient

/** Whether the build carries usable deployment values, and the services built from them. */
sealed interface AppSetup {
    /**
     * The app can log in and call Botge.
     *
     * @property oauth Builds Discord login requests.
     * @property session Owns the user's Discord tokens.
     * @property api Calls the Botge app API.
     * @property discovery Browses public 7TV rankings.
     * @property game Joins Guess rooms.
     */
    data class Ready(
        val oauth: DiscordOAuth,
        val session: AuthSession,
        val api: BotgeApi,
        val discovery: SevenTvDiscovery,
        val game: GameClient,
    ) : AppSetup

    /**
     * The build lacks a deployment value; the app explains which one.
     *
     * @property error What is missing or malformed.
     */
    data class Unconfigured(
        val error: ConfigurationError,
    ) : AppSetup
}
