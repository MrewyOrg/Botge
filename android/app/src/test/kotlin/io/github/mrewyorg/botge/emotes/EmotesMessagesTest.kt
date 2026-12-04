package io.github.mrewyorg.botge.emotes

import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import androidx.compose.ui.test.junit4.v2.createComposeRule
import androidx.compose.ui.test.onNodeWithText
import androidx.test.ext.junit.runners.AndroidJUnit4
import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.SharedGuild
import org.junit.Rule
import org.junit.Test
import org.junit.runner.RunWith
import kotlin.test.assertEquals

/** Each note shows once in the snackbar and is then marked shown. */
@RunWith(AndroidJUnit4::class)
class EmotesMessagesTest {
    @get:Rule
    val compose = createComposeRule()

    @Test
    fun showsEveryNoteOnce() {
        val notes: List<Pair<EmotesMessage, String>> =
            listOf(
                EmotesMessage.Saved("Added KEKW.") to "Added KEKW.",
                EmotesMessage.BatchSaved(2, isRemoval = false) to "Added 2 emotes.",
                EmotesMessage.BatchSaved(1, isRemoval = true) to "Removed 1 emote.",
                EmotesMessage.BatchFailed(1, 3, "Taken.") to "1 of 3 emotes failed: Taken.",
                EmotesMessage.SelectionFull to "You can change up to 12 emotes at a time.",
                EmotesMessage.Failed(ApiError.Network) to NETWORK,
            )
        var message: EmotesMessage? by mutableStateOf(null)
        var shown = 0
        compose.setContent {
            EmotesScreen(
                guild = SharedGuild("1", "Botge Lounge"),
                state = EmotesUiState(message = message),
                actions =
                    EmotesActions(
                        onMessageShown = {
                            shown++
                            message = null
                        },
                    ),
            )
        }

        for ((index, note) in notes.withIndex()) {
            message = note.first
            compose.onNodeWithText(note.second).assertExists()
            compose.waitUntil(SNACKBAR_TIMEOUT) { shown == index + 1 }
        }

        assertEquals(notes.size, shown)
    }

    private companion object {
        const val SNACKBAR_TIMEOUT = 20_000L
        const val NETWORK = "Botge could not be reached. Check your connection and try again."
    }
}
