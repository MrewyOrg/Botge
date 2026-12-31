package io.github.mrewyorg.botge.core.sync

import io.github.mrewyorg.botge.core.api.Catalog
import io.github.mrewyorg.botge.core.api.EmoteChange
import io.github.mrewyorg.botge.core.internal.toCore
import io.github.mrewyorg.botge.core.internal.toFfi
import uniffi.botge_client_uniffi.CatalogSyncHandle
import uniffi.botge_client_uniffi.CatalogPage as FfiCatalogPage
import uniffi.botge_client_uniffi.WatchEffect as FfiWatchEffect
import uniffi.botge_client_uniffi.WatchEvent as FfiWatchEvent
import uniffi.botge_client_uniffi.WatchEventInput as FfiWatchEventInput
import uniffi.botge_client_uniffi.WatchStatus as FfiWatchStatus
import uniffi.botge_client_uniffi.WatchTransition as FfiWatchTransition

/**
 * Epoch-fenced live catalog synchronization and watch state machine backed by `botge-client-core`.
 */
public class CatalogSyncSession : AutoCloseable {
    private val handle = CatalogSyncHandle()

    /** Current immutable synchronization snapshot. */
    public val snapshot: CatalogSyncSnapshot
        get() =
            CatalogSyncSnapshot(
                guildId = handle.guildId(),
                catalogEpoch = handle.catalogEpoch().toLong(),
                loadedEpoch = handle.loadedEpoch()?.toLong(),
                catalog = handle.catalog()?.toCore(),
                needsRefresh = handle.needsRefresh(),
                selectedIds = handle.selectedIds(),
                isSettingsDirty = handle.dirtySettings(),
                pendingNavigation = handle.pendingNav(),
                watchStatus = handle.watchStatus().toCore(),
                watchReconnectAttempt = handle.watchReconnectAttempt().toInt(),
                hasConnectedWatchBefore = handle.watchConnectedBefore(),
            )

    /**
     * Feeds a watch event into the embedded watch reducer.
     *
     * @param input The incoming watch event.
     * @return Updated watch status and side effects.
     */
    public fun stepWatch(input: WatchEventInput): WatchTransition =
        handle.stepWatch(input.toFfi()).toCore()

    /**
     * Requests switching to [guildId], returning `false` if blocked by dirty settings.
     *
     * @param guildId Target guild ID.
     * @return Whether the switch happened immediately.
     */
    public fun selectGuild(guildId: String): Boolean = handle.selectGuild(guildId)

    /**
     * Marks settings as having unsaved edits.
     */
    public fun editSettings() {
        handle.editSettings()
    }

    /**
     * Clears dirty settings and optionally switches to the deferred guild.
     *
     * @param proceedPending Whether to proceed with the pending guild switch.
     * @return The target guild switched to, or `null`.
     */
    public fun saveOrDiscardSettings(proceedPending: Boolean): String? =
        handle.saveOrDiscardSettings(proceedPending)

    /**
     * Advances `catalogEpoch` before starting a fresh catalog fetch.
     *
     * @return The new epoch.
     */
    public fun beginCatalogLoad(): Long = handle.beginCatalogLoad().toLong()

    /**
     * Applies a fetched [catalog] if [epoch] matches the active epoch.
     *
     * @param epoch Fetch epoch from [beginCatalogLoad].
     * @param catalog The fetched catalog.
     * @return Whether the catalog was applied.
     */
    public fun applyCatalogPage(
        epoch: Long,
        catalog: Catalog,
    ): Boolean = handle.applyCatalogPage(epoch.coerceAtLeast(0L).toULong(), catalog.toFfi())

    /**
     * Toggles selection of [emoteId] up to the 12-item batch cap.
     *
     * @param emoteId 7TV emote ID.
     * @return Whether the selection changed.
     */
    public fun toggleSelect(emoteId: String): Boolean = handle.toggleSelect(emoteId)

    /**
     * Applies batch emote changes, retaining only failed IDs in selection.
     *
     * @param results Per-emote batch outcomes.
     * @return Batch outcome summary.
     */
    public fun applyBatchResult(results: List<EmoteChange>): BatchSummary {
        val summary = handle.applyBatchResult(results.map { it.toFfi() })
        return BatchSummary(
            succeeded = summary.succeeded.toInt(),
            failed = summary.failed.toInt(),
            remainingSelected = summary.remainingSelected,
        )
    }

    override fun close() {
        handle.close()
    }

    private fun Catalog.toFfi(): FfiCatalogPage =
        FfiCatalogPage(
            message = "",
            emotes = emotes.map { it.toFfi() },
            canManageEmotes = canManageEmotes,
            canComposeDiscovery = canComposeDiscovery,
        )
}

internal fun WatchEventInput.toFfi(): FfiWatchEventInput =
    when (this) {
        WatchEventInput.Start -> FfiWatchEventInput.Start
        is WatchEventInput.TicketIssued -> FfiWatchEventInput.TicketIssued(ticket)
        WatchEventInput.TicketRejectedAuth -> FfiWatchEventInput.TicketRejectedAuth
        WatchEventInput.TicketTransientError -> FfiWatchEventInput.TicketTransientError
        WatchEventInput.SocketOpen -> FfiWatchEventInput.SocketOpen
        is WatchEventInput.Frame -> FfiWatchEventInput.Frame(event.toFfi())
        WatchEventInput.MalformedFrame -> FfiWatchEventInput.MalformedFrame
        WatchEventInput.SocketClosed -> FfiWatchEventInput.SocketClosed
        WatchEventInput.RetryTimerFired -> FfiWatchEventInput.RetryTimerFired
        WatchEventInput.Stop -> FfiWatchEventInput.Stop
    }

private fun WatchEvent.toFfi(): FfiWatchEvent =
    when (this) {
        WatchEvent.Watching -> FfiWatchEvent.Watching
        WatchEvent.Changed -> FfiWatchEvent.Changed
        is WatchEvent.Error -> FfiWatchEvent.Error(message)
    }

internal fun FfiWatchTransition.toCore(): WatchTransition =
    WatchTransition(
        status = status.toCore(),
        effects = effects.map { it.toCore() },
    )

internal fun FfiWatchStatus.toCore(): WatchStatus =
    when (this) {
        FfiWatchStatus.Idle -> {
            WatchStatus.Idle
        }

        FfiWatchStatus.Connecting -> {
            WatchStatus.Connecting
        }

        FfiWatchStatus.Live -> {
            WatchStatus.Live
        }

        is FfiWatchStatus.Disconnected -> {
            WatchStatus.Disconnected(
                attempt = attempt.toInt(),
                delayMillis = delayMs.toLong(),
            )
        }

        FfiWatchStatus.Stopped -> {
            WatchStatus.Stopped
        }
    }

private fun FfiWatchEffect.toCore(): WatchEffect =
    when (this) {
        FfiWatchEffect.FetchTicket -> WatchEffect.FetchTicket
        FfiWatchEffect.OpenSocket -> WatchEffect.OpenSocket
        is FfiWatchEffect.SendWatch -> WatchEffect.SendWatch(ticket)
        FfiWatchEffect.CloseSocket -> WatchEffect.CloseSocket
        FfiWatchEffect.RefreshCatalog -> WatchEffect.RefreshCatalog
        is FfiWatchEffect.ScheduleRetry -> WatchEffect.ScheduleRetry(delayMs.toLong())
    }
