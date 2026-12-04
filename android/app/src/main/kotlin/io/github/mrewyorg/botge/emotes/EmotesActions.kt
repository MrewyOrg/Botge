package io.github.mrewyorg.botge.emotes

import io.github.mrewyorg.botge.core.api.CatalogEmote
import io.github.mrewyorg.botge.core.emotes.EmoteFilter

/**
 * Everything the emotes screen does, as callbacks for its view model.
 *
 * @property onSelectSource Shows the catalog or a ranking.
 * @property onFilterChange Changes the search and filters.
 * @property onRefresh Reloads.
 * @property onLoadMore Loads the ranking's next page.
 * @property onRetry Retries what failed.
 * @property onAdd Adds an emote.
 * @property onRemove Removes an emote.
 * @property onStartSelecting Starts picking emotes.
 * @property onStopSelecting Stops picking emotes.
 * @property onToggle Picks or unpicks an emote.
 * @property onApplySelection Changes the picked emotes.
 * @property onMessageShown Forgets the shown note.
 * @property onOpenHistory Opens the catalog history.
 */
data class EmotesActions(
    val onSelectSource: (EmotesSource) -> Unit = {},
    val onFilterChange: (EmoteFilter) -> Unit = {},
    val onRefresh: () -> Unit = {},
    val onLoadMore: () -> Unit = {},
    val onRetry: () -> Unit = {},
    val onAdd: (CatalogEmote) -> Unit = {},
    val onRemove: (CatalogEmote) -> Unit = {},
    val onStartSelecting: () -> Unit = {},
    val onStopSelecting: () -> Unit = {},
    val onToggle: (CatalogEmote) -> Unit = {},
    val onApplySelection: () -> Unit = {},
    val onMessageShown: () -> Unit = {},
    val onOpenHistory: () -> Unit = {},
)
