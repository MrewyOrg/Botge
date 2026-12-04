package io.github.mrewyorg.botge.emotes

import androidx.compose.runtime.Composable
import androidx.compose.ui.res.pluralStringResource
import androidx.compose.ui.res.stringResource
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.api.MAX_BATCH
import io.github.mrewyorg.botge.servers.userMessage

/** The sentence the snackbar shows for this note. */
val EmotesMessage.snackbarText: String
    @Composable
    get() =
        when (this) {
            is EmotesMessage.Saved -> {
                text
            }

            is EmotesMessage.BatchSaved -> {
                pluralStringResource(
                    if (isRemoval) R.plurals.emotes_batch_removed else R.plurals.emotes_batch_added,
                    count,
                    count,
                )
            }

            is EmotesMessage.BatchFailed -> {
                pluralStringResource(R.plurals.emotes_batch_failed, total, failed, total, reason)
            }

            is EmotesMessage.Failed -> {
                error.userMessage
            }

            EmotesMessage.SelectionFull -> {
                pluralStringResource(R.plurals.emotes_selection_full, MAX_BATCH, MAX_BATCH)
            }
        }
