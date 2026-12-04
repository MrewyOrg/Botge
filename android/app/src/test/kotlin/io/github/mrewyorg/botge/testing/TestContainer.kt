package io.github.mrewyorg.botge.testing

import io.github.mrewyorg.botge.app.AppContainer
import io.github.mrewyorg.botge.app.AppSetup
import io.github.mrewyorg.botge.app.LaunchRequests
import io.github.mrewyorg.botge.core.api.BotgeApi
import io.github.mrewyorg.botge.core.auth.AuthSession
import io.github.mrewyorg.botge.core.auth.DiscordOAuth
import io.github.mrewyorg.botge.core.auth.MemorySecretStore
import io.github.mrewyorg.botge.core.auth.OAuthTokens
import io.github.mrewyorg.botge.core.config.ConfigurationError
import io.github.mrewyorg.botge.core.discovery.SevenTvDiscovery
import io.github.mrewyorg.botge.core.game.GameClient
import io.github.mrewyorg.botge.guess.GuessNotifier
import io.github.mrewyorg.botge.login.LoginCallbacks
import io.github.mrewyorg.botge.security.AdvancedProtectionStatus
import io.github.mrewyorg.botge.servers.ServerSelection
import kotlinx.serialization.json.Json
import java.time.Instant

const val APPLICATION_ID = "123456789012345678"

const val GUILDS_JSON =
    """{"guilds":[{"id":"1","name":"Alpha Beta","administrator":true},""" +
        """{"id":"2","name":"Gamma Delta Epsilon"},{"id":"3","name":"Zeta"}]}"""

const val TOKENS_JSON =
    """{"access_token":"a1","expires_in":3600,"refresh_token":"r1","scope":"identify",""" +
        """"token_type":"Bearer"}"""

/** Services backed by fakes, installed through `BotgeApplication.containerOverride`. */
class TestContainer(
    signedIn: Boolean = false,
    advancedProtectionOn: Boolean = false,
    unconfigured: ConfigurationError? = null,
) : AppContainer {
    val transport = FakeTransport()
    val sevenTv = FakeTransport()
    val rooms = FakeRooms()
    val store = MemorySecretStore()
    val protection = FakeAdvancedProtection(advancedProtectionOn)
    val selection = FakeServerSelection()
    val notifier = FakeGuessNotifier()

    init {
        if (signedIn) {
            val tokens =
                OAuthTokens("a1", "r1", Instant.now().plusSeconds(3_600).toEpochMilli(), "identify")
            store.write(
                Json.encodeToString(OAuthTokens.serializer(), tokens).toByteArray(),
                AuthSession.TOKEN_KEY,
            )
        }
    }

    val session = AuthSession(DiscordOAuth(APPLICATION_ID), transport, store)

    val api = BotgeApi("https://botge.test/app/v1", session, transport)

    override val setup: AppSetup =
        unconfigured?.let { AppSetup.Unconfigured(it) } ?: AppSetup.Ready(
            DiscordOAuth(APPLICATION_ID),
            session,
            api,
            SevenTvDiscovery(sevenTv),
            GameClient(api, rooms),
        )
    override val advancedProtection: AdvancedProtectionStatus = protection
    override val serverSelection: ServerSelection = selection
    override val loginCallbacks: LoginCallbacks = LoginCallbacks()
    override val launchRequests: LaunchRequests = LaunchRequests()
    override val guessNotifier: GuessNotifier = notifier

    /** How many times logout cleared the caches. */
    var cacheClears = 0
        private set

    override suspend fun clearCaches() {
        cacheClears++
    }
}
