package io.github.mrewyorg.botge.app

import android.content.Context
import coil3.SingletonImageLoader
import io.github.mrewyorg.botge.BuildConfig
import io.github.mrewyorg.botge.core.api.BotgeApi
import io.github.mrewyorg.botge.core.auth.AuthSession
import io.github.mrewyorg.botge.core.auth.DiscordOAuth
import io.github.mrewyorg.botge.core.config.AppConfiguration
import io.github.mrewyorg.botge.core.config.InvalidConfigurationException
import io.github.mrewyorg.botge.core.discovery.SevenTvDiscovery
import io.github.mrewyorg.botge.core.game.GameClient
import io.github.mrewyorg.botge.core.game.OkHttpSocketConnector
import io.github.mrewyorg.botge.core.net.OkHttpTransport
import io.github.mrewyorg.botge.guess.GuessNotifier
import io.github.mrewyorg.botge.guess.SystemGuessNotifier
import io.github.mrewyorg.botge.login.LoginCallbacks
import io.github.mrewyorg.botge.security.AdvancedProtectionStatus
import io.github.mrewyorg.botge.security.AndroidKeystoreKey
import io.github.mrewyorg.botge.security.KeystoreSecretStore
import io.github.mrewyorg.botge.security.SystemAdvancedProtection
import io.github.mrewyorg.botge.servers.PreferencesServerSelection
import io.github.mrewyorg.botge.servers.ServerSelection
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.withContext
import okhttp3.OkHttpClient

/**
 * Builds the production services from the values compiled into [BuildConfig].
 *
 * @param context The application context.
 * @param apiBaseUrl The Botge API base URL text.
 * @param discordApplicationId The Discord application ID text.
 * @param allowsLocalHttp Whether plain HTTP to a local network host is accepted.
 */
class DefaultAppContainer(
    context: Context,
    apiBaseUrl: String = BuildConfig.API_BASE_URL,
    discordApplicationId: String = BuildConfig.DISCORD_APPLICATION_ID,
    allowsLocalHttp: Boolean = BuildConfig.DEBUG,
) : AppContainer {
    /** One HTTP client for the API, Discord, Guess rooms and images, so connections are shared. */
    val httpClient: OkHttpClient = OkHttpClient()

    override val setup: AppSetup =
        makeSetup(context, apiBaseUrl, discordApplicationId, allowsLocalHttp)

    /**
     * The client Coil loads images with: [httpClient], plus the bearer token for Guess round
     * images, which Botge serves only to seated players.
     */
    val imageHttpClient: OkHttpClient by lazy {
        val authorization = (setup as? AppSetup.Ready)?.api?.roundImageAuthorization()
        authorization?.let { httpClient.newBuilder().addInterceptor(it).build() } ?: httpClient
    }

    override val advancedProtection: AdvancedProtectionStatus = SystemAdvancedProtection(context)

    override val serverSelection: ServerSelection = PreferencesServerSelection(context)

    override val loginCallbacks: LoginCallbacks = LoginCallbacks()

    override val launchRequests: LaunchRequests = LaunchRequests()

    override val guessNotifier: GuessNotifier = SystemGuessNotifier(context)

    private val application = context.applicationContext

    override suspend fun clearCaches() {
        val images = SingletonImageLoader.get(application)
        images.memoryCache?.clear()
        withContext(Dispatchers.IO) { images.diskCache?.clear() }
    }

    private fun makeSetup(
        context: Context,
        apiBaseUrl: String,
        discordApplicationId: String,
        allowsLocalHttp: Boolean,
    ): AppSetup {
        val configuration =
            try {
                AppConfiguration.from(apiBaseUrl, discordApplicationId, allowsLocalHttp)
            } catch (error: InvalidConfigurationException) {
                return AppSetup.Unconfigured(error.error)
            }
        val transport = OkHttpTransport(httpClient)
        val oauth = DiscordOAuth(configuration.discordApplicationId)
        val store =
            KeystoreSecretStore(context.noBackupFilesDir) { AndroidKeystoreKey.getOrCreate() }
        val session = AuthSession(oauth, transport, store)
        val api = BotgeApi(configuration.apiBaseUrl, session, transport)
        return AppSetup.Ready(
            oauth,
            session,
            api,
            SevenTvDiscovery(transport),
            GameClient(api, OkHttpSocketConnector(httpClient)),
        )
    }
}
