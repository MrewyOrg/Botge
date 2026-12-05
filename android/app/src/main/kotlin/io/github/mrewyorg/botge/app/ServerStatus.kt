package io.github.mrewyorg.botge.app

import kotlinx.coroutines.flow.MutableSharedFlow
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.SharedFlow
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asSharedFlow
import kotlinx.coroutines.flow.asStateFlow

/**
 * What one server's destinations share: whether switching away would lose something, and when the
 * catalog was restored, which changes both the emotes and the settings.
 */
class ServerStatus {
    private val playing = MutableStateFlow(false)
    private val unsaved = MutableStateFlow(false)
    private val restores = MutableSharedFlow<Unit>(extraBufferCapacity = 1)

    /** Whether a Guess match is running in the server. */
    val isPlayingGuess: StateFlow<Boolean> = playing.asStateFlow()

    /** Whether the server settings have unsaved changes. */
    val hasUnsavedSettings: StateFlow<Boolean> = unsaved.asStateFlow()

    /** Emits after a catalog restore, which may also have changed the settings. */
    val catalogRestores: SharedFlow<Unit> = restores.asSharedFlow()

    /**
     * Records whether a Guess match is running.
     *
     * @param isPlaying Whether the match runs.
     */
    fun guessPlaying(isPlaying: Boolean) {
        playing.value = isPlaying
    }

    /**
     * Records whether the server settings have unsaved changes.
     *
     * @param hasChanges Whether any draft differs from the saved settings.
     */
    fun settingsChanged(hasChanges: Boolean) {
        unsaved.value = hasChanges
    }

    /** Tells the emotes and the settings that a catalog revision was restored. */
    fun catalogRestored() {
        restores.tryEmit(Unit)
    }
}
