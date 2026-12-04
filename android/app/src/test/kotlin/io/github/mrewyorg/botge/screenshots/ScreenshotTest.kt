package io.github.mrewyorg.botge.screenshots

import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import androidx.compose.ui.test.junit4.v2.createComposeRule
import androidx.compose.ui.test.onRoot
import com.github.takahirom.roborazzi.ExperimentalRoborazziApi
import com.github.takahirom.roborazzi.captureRoboImage
import com.github.takahirom.roborazzi.captureScreenRoboImage
import io.github.mrewyorg.botge.app.AppSetup
import io.github.mrewyorg.botge.app.ConfigurationErrorScreen
import io.github.mrewyorg.botge.app.SignedInRoute
import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.Catalog
import io.github.mrewyorg.botge.core.api.CatalogEdit
import io.github.mrewyorg.botge.core.api.CatalogHistory
import io.github.mrewyorg.botge.core.api.CatalogRestorePreview
import io.github.mrewyorg.botge.core.api.CatalogRevision
import io.github.mrewyorg.botge.core.api.EmotePolicy
import io.github.mrewyorg.botge.core.api.SharedGuild
import io.github.mrewyorg.botge.core.auth.LoginFailure
import io.github.mrewyorg.botge.core.config.ConfigurationError
import io.github.mrewyorg.botge.core.discovery.DiscoveryMode
import io.github.mrewyorg.botge.core.emotes.EmoteFilter
import io.github.mrewyorg.botge.core.emotes.MotionFilter
import io.github.mrewyorg.botge.core.emotes.OverlayFilter
import io.github.mrewyorg.botge.emotes.DiscoveryState
import io.github.mrewyorg.botge.emotes.EmoteFilterSheet
import io.github.mrewyorg.botge.emotes.EmotePreviewSheet
import io.github.mrewyorg.botge.emotes.EmotesActions
import io.github.mrewyorg.botge.emotes.EmotesScreen
import io.github.mrewyorg.botge.emotes.EmotesSource
import io.github.mrewyorg.botge.emotes.EmotesUiState
import io.github.mrewyorg.botge.history.CatalogHistoryScreen
import io.github.mrewyorg.botge.history.CatalogHistoryUiState
import io.github.mrewyorg.botge.login.LoginError
import io.github.mrewyorg.botge.login.LoginScreen
import io.github.mrewyorg.botge.login.LoginUiState
import io.github.mrewyorg.botge.servers.ServersScreen
import io.github.mrewyorg.botge.servers.ServersUiState
import io.github.mrewyorg.botge.testing.GUILDS_JSON
import io.github.mrewyorg.botge.testing.TestContainer
import io.github.mrewyorg.botge.testing.catalogJson
import io.github.mrewyorg.botge.testing.emote
import io.github.mrewyorg.botge.testing.installFakeEmoteImages
import io.github.mrewyorg.botge.ui.BotgeTheme
import org.junit.Before
import org.junit.Rule
import org.junit.Test
import org.junit.runner.RunWith
import org.robolectric.ParameterizedRobolectricTestRunner
import org.robolectric.RuntimeEnvironment
import org.robolectric.annotation.Config
import org.robolectric.annotation.GraphicsMode
import java.time.ZoneOffset

/**
 * Renders every screen on a phone and a tablet, in light and dark, with Botge's own colors.
 *
 * Record reviewed images with `botge-dev android screenshots --record`; CI compares against them.
 */
@RunWith(ParameterizedRobolectricTestRunner::class)
@GraphicsMode(GraphicsMode.Mode.NATIVE)
@Config(sdk = [36])
class ScreenshotTest(
    private val device: Device,
    private val isDark: Boolean,
) {
    @get:Rule
    val compose = createComposeRule()

    private val appearance: String
        get() = if (isDark) "dark" else "light"

    @Before
    fun configureDevice() {
        installFakeEmoteImages(RuntimeEnvironment.getApplication())
        RuntimeEnvironment.setQualifiers(device.qualifiers)
        if (isDark) {
            RuntimeEnvironment.setQualifiers("+night")
        }
    }

    private fun setThemedContent(content: @Composable () -> Unit) {
        compose.setContent {
            BotgeTheme(
                darkTheme = isDark,
                dynamicColor = false,
                content = content,
            )
        }
    }

    private fun save(name: String) {
        compose
            .onRoot()
            .captureRoboImage("src/test/screenshots/${name}_${device.label}_$appearance.png")
    }

    /** Saves every window, so sheets and dialogs above the screen are included. */
    @OptIn(ExperimentalRoborazziApi::class)
    private fun saveScreen(name: String) {
        compose.waitForIdle()
        captureScreenRoboImage("src/test/screenshots/${name}_${device.label}_$appearance.png")
    }

    private fun capture(
        name: String,
        content: @Composable () -> Unit,
    ) {
        setThemedContent(content)
        save(name)
    }

    @Test
    fun login() =
        capture("login") { LoginScreen(LoginUiState(), isAdvancedProtectionOn = false, {}) }

    @Test
    fun loginWithErrorUnderAdvancedProtection() =
        capture("login_error_advanced_protection") {
            LoginScreen(
                LoginUiState(error = LoginError.Discord(LoginFailure.Network)),
                isAdvancedProtectionOn = true,
                {},
            )
        }

    @Test
    fun loginInProgress() =
        capture("login_in_progress") {
            LoginScreen(LoginUiState(isSigningIn = true), isAdvancedProtectionOn = false, {})
        }

    @Test
    fun servers() =
        capture("servers") {
            ServersScreen(
                ServersUiState(guilds = GUILDS, hasLoaded = true, selectedId = "2"),
                {},
                {},
                {},
            )
        }

    @Test
    fun serversEmpty() =
        capture("servers_empty") { ServersScreen(ServersUiState(hasLoaded = true), {}, {}, {}) }

    @Test
    fun serversFailed() =
        capture("servers_failed") {
            ServersScreen(ServersUiState(failure = ApiError.Network), {}, {}, {})
        }

    @Test
    fun serversLoading() =
        capture("servers_loading") {
            ServersScreen(ServersUiState(isRefreshing = true), {}, {}, {})
        }

    @Test
    fun signedInEmotes() {
        val container = TestContainer(signedIn = true)
        container.transport.route("/guilds", 200, GUILDS_JSON)
        container.transport.route("/catalog", 200, catalogJson(CATALOG))
        container.selection.select("1")
        val setup = container.setup as AppSetup.Ready
        setThemedContent { SignedInRoute(setup, container) }
        compose.waitUntil { container.transport.sent("/catalog").isNotEmpty() }
        compose.waitForIdle()
        save("app_emotes")
    }

    @Test
    fun trending() =
        capture("emotes_trending") {
            EmotesScreen(
                GUILD,
                EmotesUiState(
                    source = EmotesSource.Trending,
                    catalog = Catalog(CATALOG, canManageEmotes = true),
                    filters =
                        mapOf(EmotesSource.Trending to EmoteFilter(motion = MotionFilter.Animated)),
                    discoveries =
                        mapOf(
                            DiscoveryMode.Trending to
                                DiscoveryState(
                                    EmoteFilter(motion = MotionFilter.Animated),
                                    emotes =
                                        (100..129).map {
                                            emote(
                                                it,
                                                "Trending$it",
                                                isAdded =
                                                    it == 101,
                                            )
                                        },
                                    page = 1,
                                    pageCount = 4,
                                ),
                        ),
                ),
                EmotesActions(),
            )
        }

    @Test
    fun selecting() =
        capture("emotes_selecting") {
            EmotesScreen(
                GUILD,
                EmotesUiState(
                    catalog = Catalog(CATALOG, canManageEmotes = true),
                    isSelecting = true,
                    selectedIds = listOfNotNull(CATALOG[0].sevenTvId, CATALOG[3].sevenTvId),
                ),
                EmotesActions(),
            )
        }

    @Test
    fun emotesFailed() =
        capture("emotes_failed") {
            EmotesScreen(GUILD, EmotesUiState(catalogFailure = ApiError.Network), EmotesActions())
        }

    @Test
    fun emotesEmpty() =
        capture("emotes_empty") {
            EmotesScreen(GUILD, EmotesUiState(catalog = Catalog(emptyList())), EmotesActions())
        }

    @Test
    fun emotePreview() {
        setThemedContent {
            EmotesScreen(
                GUILD,
                EmotesUiState(catalog = Catalog(CATALOG, canManageEmotes = true)),
                EmotesActions(),
            )
            EmotePreviewSheet(
                emote = CATALOG[0],
                guildName = GUILD.name,
                canAdd = false,
                canRemove = true,
                isSaving = false,
                onAdd = {},
                onRemove = {},
                onDismiss = {},
            )
        }
        saveScreen("emote_preview")
    }

    @Test
    fun emoteFilters() {
        setThemedContent {
            EmotesScreen(GUILD, EmotesUiState(catalog = Catalog(CATALOG)), EmotesActions())
            EmoteFilterSheet(
                filter = EmoteFilter(overlay = OverlayFilter.Regular, tags = "cat, dance"),
                offersAddedOnly = true,
                onChange = {},
                onDismiss = {},
            )
        }
        saveScreen("emote_filters")
    }

    @Test
    fun history() =
        capture("history") {
            CatalogHistoryScreen(
                state =
                    CatalogHistoryUiState(
                        history = HISTORY,
                        preview =
                            CatalogRestorePreview(
                                currentRevision = 5,
                                targetRevision = 3,
                                added = listOf("Clap", "Pog"),
                                removed = listOf("KEKW"),
                                orderChanged = true,
                                currentSettings =
                                    EmotePolicy(
                                        sevenTvSet = null,
                                        allowsEveryone = false,
                                    ),
                                restoredSettings =
                                    EmotePolicy(
                                        allowsEveryone = true,
                                        allowedRoleIds = listOf("123"),
                                    ),
                            ),
                    ),
                onBack = {},
                onRefresh = {},
                onPreview = {},
                onRestore = {},
                zone = ZoneOffset.UTC,
            )
        }

    @Test
    fun configurationErrors() {
        var shown by mutableStateOf(ConfigurationError.MissingApiBaseUrl)
        setThemedContent { ConfigurationErrorScreen(shown) }
        ConfigurationError.entries.forEach { error ->
            shown = error
            save("config_${error.name}")
        }
    }

    /**
     * A screen size to render.
     *
     * @property label The file name part.
     * @property qualifiers Robolectric resource qualifiers for the size and density.
     */
    enum class Device(
        val label: String,
        val qualifiers: String,
    ) {
        Phone("phone", "w411dp-h914dp-normal-long-notround-any-420dpi-keyshidden-nonav"),
        Tablet("tablet", "w1280dp-h800dp-large-long-notround-any-240dpi-keyshidden-nonav"),
    }

    private companion object {
        val GUILD = SharedGuild("1", "Botge Lounge", isAdministrator = true)

        val CATALOG =
            listOf(
                emote(1, "KEKW", isAdded = true, tags = listOf("laugh", "lol")),
                emote(2, "PepeDance", isAdded = true),
                emote(3, "Clap"),
                emote(4, "catJAM", isAdded = true),
                emote(5, "Pog"),
                emote(6, "monkaS"),
                emote(7, "EZ"),
                emote(8, "Sadge"),
                emote(9, "PogU"),
                emote(10, "WideHardo"),
                emote(11, "peepoHappy"),
                emote(12, "AYAYA"),
                emote(13, "Kappa"),
                emote(14, "LULW"),
            )

        val HISTORY =
            CatalogHistory(
                currentRevision = 5,
                revisions =
                    listOf(
                        CatalogRevision(
                            5,
                            1_764_844_800,
                            "123456789",
                            CatalogEdit("added", name = "catJAM"),
                        ),
                        CatalogRevision(
                            4,
                            1_764_758_400,
                            "123456789",
                            CatalogEdit("removed", name = "Clap"),
                        ),
                        CatalogRevision(
                            3,
                            1_764_672_000,
                            null,
                            CatalogEdit("restored", revision = 1),
                        ),
                        CatalogRevision(2, 1_764_585_600, "987654321", CatalogEdit("settings")),
                        CatalogRevision(1, 1_764_499_200, null, CatalogEdit("baseline")),
                    ),
            )

        val GUILDS =
            listOf(
                SharedGuild("1", "Botge Lounge", isAdministrator = true),
                SharedGuild("2", "Emote Workshop"),
                SharedGuild("3", "😀 Late Night Gaming Club With A Very Long Server Name"),
            )

        @JvmStatic
        @ParameterizedRobolectricTestRunner.Parameters(name = "{0}, dark={1}")
        fun parameters(): List<Array<Any>> =
            Device.entries.flatMap { device -> listOf(false, true).map { arrayOf(device, it) } }
    }
}
