package io.github.mrewyorg.botge.history

import androidx.compose.ui.test.junit4.v2.createComposeRule
import androidx.compose.ui.test.onNodeWithTag
import androidx.test.ext.junit.runners.AndroidJUnit4
import io.github.mrewyorg.botge.core.api.CatalogHistory
import io.github.mrewyorg.botge.core.api.CatalogRestorePreview
import io.github.mrewyorg.botge.core.api.EmotePolicy
import org.junit.Rule
import org.junit.Test
import org.junit.runner.RunWith
import java.time.ZoneOffset

/** Unsaved server settings replace the restore button with a note, as on iPhone. */
@RunWith(AndroidJUnit4::class)
class CatalogHistoryScreenTest {
    @get:Rule
    val compose = createComposeRule()

    @Test
    fun unsavedSettingsBlockTheRestore() {
        compose.setContent {
            CatalogHistoryScreen(
                state =
                    CatalogHistoryUiState(
                        history = CatalogHistory(currentRevision = 5, revisions = emptyList()),
                        preview = PREVIEW,
                        isRestoreBlocked = true,
                    ),
                onBack = {},
                onRefresh = {},
                onPreview = {},
                onRestore = {},
                zone = ZoneOffset.UTC,
            )
        }

        compose.onNodeWithTag("history.blocked").assertExists()
        compose.onNodeWithTag("history.restore").assertDoesNotExist()
    }

    private companion object {
        val PREVIEW =
            CatalogRestorePreview(
                currentRevision = 5,
                targetRevision = 3,
                added = listOf("Clap"),
                removed = emptyList(),
                orderChanged = false,
                currentSettings = EmotePolicy(),
                restoredSettings = EmotePolicy(),
            )
    }
}
