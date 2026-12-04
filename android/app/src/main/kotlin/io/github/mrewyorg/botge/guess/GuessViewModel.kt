package io.github.mrewyorg.botge.guess

import android.os.SystemClock
import androidx.lifecycle.ViewModel
import androidx.lifecycle.viewModelScope
import io.github.mrewyorg.botge.app.ServerStatus
import io.github.mrewyorg.botge.core.api.SharedGuild
import io.github.mrewyorg.botge.core.game.GameClient
import io.github.mrewyorg.botge.core.game.GameCommand
import io.github.mrewyorg.botge.core.game.GameRoomCode
import io.github.mrewyorg.botge.core.game.limitedGuess
import kotlinx.coroutines.Job
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asStateFlow
import kotlinx.coroutines.flow.combine
import kotlinx.coroutines.flow.distinctUntilChanged
import kotlinx.coroutines.flow.map
import kotlinx.coroutines.flow.update
import kotlinx.coroutines.launch

/** The Activity's reconnect waits, in milliseconds. */
private val RECONNECT_DELAYS = listOf(1_000L, 2_000L, 4_000L)

/**
 * One server's Guess room: the connection, the room state and the guess.
 *
 * The match keeps going while other destinations show, and ends with the server's scope when the
 * member switches servers or logs out. After a dropped connection it joins again after 1, 2 and 4
 * seconds, like the Activity, then offers to try again; a connection counts as working only once
 * the room has sent a message.
 *
 * @param game Joins rooms.
 * @param guild The server whose emotes the game shows.
 * @param notifier Shows the match in an ongoing notification.
 * @param onSignedOut Logs out when Discord no longer accepts the login.
 * @param status Learns whether a match is running, so switching servers can ask first.
 * @param reconnectDelays Waits before each automatic reconnect, in milliseconds.
 * @param clock The monotonic clock, in milliseconds.
 */
class GuessViewModel(
    game: GameClient,
    guild: SharedGuild,
    private val notifier: GuessNotifier,
    onSignedOut: () -> Unit,
    private val status: ServerStatus = ServerStatus(),
    reconnectDelays: List<Long> = RECONNECT_DELAYS,
    clock: () -> Long = SystemClock::elapsedRealtime,
) : ViewModel() {
    private val state = MutableStateFlow(GuessUiState())
    private val server = MutableStateFlow(guild)
    private val session = GuessRoomSession(game, state, reconnectDelays, clock, onSignedOut)
    private var playing: Job? = null

    /** What the Guess tab shows. */
    val uiState: StateFlow<GuessUiState> = state.asStateFlow()

    init {
        viewModelScope.launch {
            combine(state.map { it.progress }.distinctUntilChanged(), server, ::Pair)
                .collect { (progress, guild) ->
                    status.guessPlaying(progress != null)
                    if (progress == null) {
                        notifier.cancel(guild.id)
                    } else {
                        notifier.show(guild, progress)
                    }
                }
        }
    }

    /**
     * Follows the server's latest name and roles from the server list.
     *
     * @param guild The same server, as last loaded.
     */
    fun updateGuild(guild: SharedGuild) {
        if (guild.id == server.value.id) {
            server.value = guild
        }
    }

    /**
     * Opens [room] and joins it; the screen asks once for the notification permission.
     *
     * @param room The room to join.
     */
    fun open(room: GameRoomCode) {
        state.value = GuessUiState(room = room, asksNotificationPermission = true)
        play()
    }

    /** Records that the notification permission was asked for, so it is not asked again. */
    fun notificationPermissionAsked() {
        state.update { it.copy(asksNotificationPermission = false) }
    }

    /** Records that the screen showed the latest wrong guess, so it is not shown again. */
    fun wrongGuessShown() {
        state.update { it.copy(shownWrongGuesses = it.wrongGuesses) }
    }

    /** Leaves the room, which frees the player's place in it. */
    fun leave() {
        playing?.cancel()
        state.value = GuessUiState()
    }

    /** Tries again after the connection failed. */
    fun retry() {
        if (state.value.room != null) {
            state.update { it.copy(connection = GuessConnection.Joining) }
            play()
        }
    }

    /** Starts a match; the room ignores it while one is running. */
    fun start() {
        session.send(viewModelScope, GameCommand.Start)
    }

    /**
     * Updates the typed guess, cut to the hint's length while a round is open.
     *
     * @param text The field's text.
     */
    fun updateGuess(text: String) {
        state.update { it.copy(guess = it.game?.limitedGuess(text) ?: text) }
    }

    /** Sends the typed guess and clears the field. */
    fun submitGuess() {
        val text = state.value.guess.trim()
        if (!state.value.isGuessing || text.isEmpty()) {
            return
        }
        state.update { it.copy(guess = "", isLastGuessWrong = false) }
        session.send(viewModelScope, GameCommand.Guess(text))
    }

    override fun onCleared() {
        playing?.cancel()
        status.guessPlaying(false)
        notifier.cancel(server.value.id)
    }

    private fun play() {
        playing?.cancel()
        val room = state.value.room ?: return
        playing = viewModelScope.launch { session.play(room, server.value.id) }
    }
}
