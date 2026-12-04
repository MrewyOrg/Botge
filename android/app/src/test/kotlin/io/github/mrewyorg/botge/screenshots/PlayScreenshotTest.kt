package io.github.mrewyorg.botge.screenshots

import android.os.SystemClock
import io.github.mrewyorg.botge.core.api.EmotePolicy
import io.github.mrewyorg.botge.core.api.SharedGuild
import io.github.mrewyorg.botge.core.game.GameGuess
import io.github.mrewyorg.botge.core.game.GamePhase
import io.github.mrewyorg.botge.core.game.GameRoomCode
import io.github.mrewyorg.botge.core.game.GameScore
import io.github.mrewyorg.botge.core.game.GameState
import io.github.mrewyorg.botge.core.settings.BorderColor
import io.github.mrewyorg.botge.core.settings.EmotePolicyOptions
import io.github.mrewyorg.botge.core.settings.GuildRole
import io.github.mrewyorg.botge.core.settings.VoiceChannel
import io.github.mrewyorg.botge.core.settings.VoiceOptions
import io.github.mrewyorg.botge.core.settings.VoiceSettings
import io.github.mrewyorg.botge.guess.GuessActions
import io.github.mrewyorg.botge.guess.GuessConnection
import io.github.mrewyorg.botge.guess.GuessRoomScreen
import io.github.mrewyorg.botge.guess.GuessStartScreen
import io.github.mrewyorg.botge.guess.GuessUiState
import io.github.mrewyorg.botge.server.RolePickerDialog
import io.github.mrewyorg.botge.server.ServerDrafts
import io.github.mrewyorg.botge.server.ServerSettingsActions
import io.github.mrewyorg.botge.server.ServerSettingsScreen
import io.github.mrewyorg.botge.server.ServerSettingsUiState
import org.junit.Test
import org.junit.runner.RunWith
import org.robolectric.ParameterizedRobolectricTestRunner
import org.robolectric.annotation.Config
import org.robolectric.annotation.GraphicsMode

/** Renders the server settings and Guess screens on a phone and a tablet, in light and dark. */
@RunWith(ParameterizedRobolectricTestRunner::class)
@GraphicsMode(GraphicsMode.Mode.NATIVE)
@Config(sdk = [36])
class PlayScreenshotTest(
    device: Device,
    isDark: Boolean,
) : ScreenshotHarness(device, isDark) {
    @Test
    fun serverSettings() =
        capture("server_settings") {
            ServerSettingsScreen(GUILD, SETTINGS, ServerSettingsActions())
        }

    @Test
    fun serverSettingsChanged() =
        capture("server_settings_changed") {
            val drafts = SETTINGS.drafts
            ServerSettingsScreen(
                GUILD,
                SETTINGS.copy(
                    drafts =
                        drafts.copy(
                            voice = drafts.voice.copy(status = "x".repeat(130)),
                            borderPick = BorderColor(0x00C2A8),
                        ),
                ),
                ServerSettingsActions(),
            )
        }

    @Test
    fun serverSettingsForMembers() =
        capture("server_settings_member") {
            ServerSettingsScreen(
                SharedGuild("2", "Emote Workshop"),
                ServerSettingsUiState(
                    isAdministrator = false,
                    hasLoaded = true,
                    hasLoadedBorder = true,
                ),
                ServerSettingsActions(),
            )
        }

    @Test
    fun managerRoles() {
        setThemedContent {
            ServerSettingsScreen(GUILD, SETTINGS, ServerSettingsActions())
            RolePickerDialog(SETTINGS, onToggle = {}, onDismiss = {})
        }
        saveScreen("server_roles")
    }

    @Test
    fun guessStart() = capture("guess_start") { GuessStartScreen(GUILD, onOpen = {}) }

    @Test
    fun guessLobby() =
        captureRoom("guess_lobby", GameState(GamePhase.Lobby, rounds = 5, players = PLAYERS))

    @Test
    fun guessRound() {
        val round =
            GameState(
                GamePhase.Round,
                round = 2,
                rounds = 5,
                roundMillis = ROUND_MILLIS,
                players = PLAYERS,
                remainingMillis = ROUND_MILLIS / 2,
                image = "tok",
                hint = "K__W",
                guesses = listOf(GameGuess("9001", "KEKL"), GameGuess("77", "LUL")),
            )
        compose.mainClock.autoAdvance = false
        captureRoom("guess_round", round, guess = "KE")
    }

    @Test
    fun guessReveal() =
        captureRoom(
            "guess_reveal",
            GameState(
                GamePhase.Reveal,
                round = 2,
                rounds = 5,
                players = PLAYERS,
                image = "tok",
                answer = "KEKW",
                winner = "42",
                points = 3,
                guesses = listOf(GameGuess("9001", "KEKL"), GameGuess("42", "KEKW")),
            ),
        )

    @Test
    fun guessFinal() =
        captureRoom(
            "guess_final",
            GameState(GamePhase.Final, round = 5, rounds = 5, players = PLAYERS),
        )

    @Test
    fun guessRefused() =
        capture("guess_refused") {
            GuessRoomScreen(
                GUILD,
                ROOM,
                GuessUiState(ROOM, GuessConnection.Failed(roomMessage = "This room is full.")),
                GuessActions(),
            )
        }

    private fun captureRoom(
        name: String,
        game: GameState,
        guess: String = "",
    ) {
        val state =
            GuessUiState(
                room = ROOM,
                connection = GuessConnection.Connected,
                game = game,
                receivedAt = SystemClock.elapsedRealtime(),
                player = "42",
                imageUrl = game.image?.let { "https://botge.test/app/v1/game/image/$it" },
                guess = guess,
            )
        setThemedContent { GuessRoomScreen(GUILD, ROOM, state, GuessActions()) }
        if (!compose.mainClock.autoAdvance) {
            compose.mainClock.advanceTimeBy(FRAME_MILLIS)
        }
        save(name)
    }

    private companion object {
        const val ROUND_MILLIS = 20_000
        const val FRAME_MILLIS = 500L

        val GUILD = SharedGuild("1", "Botge Lounge", isAdministrator = true)
        val ROOM = requireNotNull(GameRoomCode.parse("K7QF2M"))
        val PLAYERS = listOf(GameScore("42", 7), GameScore("9001", 4), GameScore("77", 0))

        val SETTINGS =
            ServerSettingsUiState(
                isAdministrator = true,
                voice =
                    VoiceOptions(
                        VoiceSettings("c1", isStatusEnabled = true, status = "🎮 Gaming"),
                        listOf(VoiceChannel("c1", "Lounge"), VoiceChannel("c2", "Stage")),
                    ),
                policy =
                    EmotePolicyOptions(
                        EmotePolicy(
                            sevenTvSet = "01ARZ3NDEKTSV4RRFFQ69G5FAV",
                            allowsEveryone = false,
                            allowedRoleIds = listOf("r1", "r2"),
                        ),
                        listOf(
                            GuildRole("r1", "Mods"),
                            GuildRole("r2", "VIP"),
                            GuildRole("r3", "Artists"),
                        ),
                    ),
                border = BorderColor(0xFF8800),
                hasLoaded = true,
                hasLoadedBorder = true,
                drafts =
                    ServerDrafts(
                        voice = VoiceSettings("c1", isStatusEnabled = true, status = "🎮 Gaming"),
                        policy =
                            EmotePolicy(
                                sevenTvSet = "01ARZ3NDEKTSV4RRFFQ69G5FAV",
                                allowsEveryone = false,
                                allowedRoleIds = listOf("r1", "r2"),
                            ),
                        isBorderEnabled = true,
                        borderPick = BorderColor(0xFF8800),
                    ),
            )

        @JvmStatic
        @ParameterizedRobolectricTestRunner.Parameters(name = "{0}, dark={1}")
        fun parameters(): List<Array<Any>> = ScreenshotHarness.parameters()
    }
}
