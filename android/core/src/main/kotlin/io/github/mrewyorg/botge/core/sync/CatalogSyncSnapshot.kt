package io.github.mrewyorg.botge.core.sync

import io.github.mrewyorg.botge.core.api.Catalog

/**
 * Snapshot of [CatalogSyncSession] state.
 *
 * @property guildId Active guild ID, if any.
 * @property catalogEpoch Current monotonic catalog epoch.
 * @property loadedEpoch Latest applied catalog epoch, if any.
 * @property catalog Currently loaded catalog page, if any.
 * @property needsRefresh Whether a catalog refresh is currently pending.
 * @property selectedIds Selected 7TV emote IDs.
 * @property isSettingsDirty Whether settings have unsaved edits.
 * @property pendingNavigation Pending guild navigation blocked behind unsaved settings, if any.
 * @property watchStatus Current watch status.
 * @property watchReconnectAttempt Watch reconnect attempt counter.
 * @property hasConnectedWatchBefore Whether the watch reducer has previously connected.
 */
public data class CatalogSyncSnapshot(
    val guildId: String?,
    val catalogEpoch: Long,
    val loadedEpoch: Long?,
    val catalog: Catalog?,
    val needsRefresh: Boolean,
    val selectedIds: List<String>,
    val isSettingsDirty: Boolean,
    val pendingNavigation: String?,
    val watchStatus: WatchStatus,
    val watchReconnectAttempt: Int,
    val hasConnectedWatchBefore: Boolean,
)
