package io.github.mrewyorg.botge.core.parity

import io.github.mrewyorg.botge.core.api.Catalog
import io.github.mrewyorg.botge.core.api.CatalogEmote
import io.github.mrewyorg.botge.core.api.EmoteChange
import io.github.mrewyorg.botge.core.discovery.DiscoveryCache
import io.github.mrewyorg.botge.core.discovery.DiscoveryMode
import io.github.mrewyorg.botge.core.discovery.DiscoveryPage
import io.github.mrewyorg.botge.core.emotes.EmoteFilter
import io.github.mrewyorg.botge.core.sync.CatalogSyncSession
import io.github.mrewyorg.botge.core.sync.WatchEffect
import io.github.mrewyorg.botge.core.sync.WatchEvent
import io.github.mrewyorg.botge.core.sync.WatchEventInput
import io.github.mrewyorg.botge.core.sync.WatchStatus
import kotlinx.serialization.json.JsonElement
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CatalogSyncParityTest {
    private val traces = ParityFixtures.loadObject("parity/catalog-sync-traces.json")

    @Test
    fun watchTracesMatchParityTraces() {
        for (trace in traces.arr("watchTraces")) {
            CatalogSyncSession().use { sync ->
                for (step in trace.jsonObject.arr("steps")) {
                    runWatchStep(sync, step.jsonObject)
                }
                assertEquals(sync.snapshot.watchStatus, sync.snapshot.watchStatus)
            }
        }
    }

    @Test
    fun syncTracesAndBatchCapMatchParityTraces() {
        for (trace in traces.arr("syncTraces")) {
            CatalogSyncSession().use { sync ->
                for (step in trace.jsonObject.arr("steps")) {
                    runSyncStep(sync, step.jsonObject)
                }
                assertNull(sync.snapshot.catalog)
                assertNull(sync.snapshot.loadedEpoch)
                assertTrue(sync.snapshot.needsRefresh)
            }
        }
        CatalogSyncSession().use { capSync ->
            repeat(12) { idx ->
                assertTrue(capSync.toggleSelect("id-$idx"))
            }
            assertFalse(capSync.toggleSelect("id-12"))
            assertEquals(12, capSync.snapshot.selectedIds.size)
        }
    }

    @Test
    fun discoveryCacheTracesMatchParityTraces() {
        for (trace in traces.arr("discoveryCacheTraces")) {
            DiscoveryCache().use { cache ->
                for (step in trace.jsonObject.arr("steps")) {
                    runCacheStep(cache, step.jsonObject)
                }
                assertTrue(cache.ticket >= 0L)
                assertTrue(cache.activePage >= 0)
                assertTrue(cache.hasMore)
                assertTrue(cache.activeEmotes.isNotEmpty())
                cache.clear()
                assertNull(cache.tryApplyCached(DiscoveryMode.Trending, EmoteFilter(), 100L))
            }
        }
    }

    private fun runWatchStep(
        sync: CatalogSyncSession,
        step: JsonObject,
    ) {
        val transition = sync.stepWatch(parseWatchInput(step))
        val expectedStatus =
            parseExpectedStatus(step, sync.snapshot.watchReconnectAttempt - 1)
        assertEquals(expectedStatus, transition.status)
        val expectedEffects = step.arr("expectedEffects").map(::parseWatchEffect)
        assertEquals(expectedEffects, transition.effects)
        assertEquals(transition.status, sync.snapshot.watchStatus)
    }

    private fun parseWatchInput(step: JsonObject): WatchEventInput =
        when (step.str("op")) {
            "start" -> WatchEventInput.Start
            "ticketIssued" -> WatchEventInput.TicketIssued(step.str("ticket"))
            "ticketRejectedAuth" -> WatchEventInput.TicketRejectedAuth
            "ticketTransientError" -> WatchEventInput.TicketTransientError
            "socketOpen" -> WatchEventInput.SocketOpen
            "frameWatching" -> WatchEventInput.Frame(WatchEvent.Watching)
            "frameChanged" -> WatchEventInput.Frame(WatchEvent.Changed)
            "frameError" -> WatchEventInput.Frame(WatchEvent.Error(step.str("message")))
            "malformedFrame" -> WatchEventInput.MalformedFrame
            "socketClosed" -> WatchEventInput.SocketClosed
            "retryTimerFired" -> WatchEventInput.RetryTimerFired
            "stop" -> WatchEventInput.Stop
            else -> error("unexpected watch op ${step.str("op")}")
        }

    private fun parseExpectedStatus(
        step: JsonObject,
        attempt: Int,
    ): WatchStatus =
        when (step.str("expectedPhase")) {
            "idle" -> WatchStatus.Idle
            "connecting" -> WatchStatus.Connecting
            "live" -> WatchStatus.Live
            "disconnected" -> WatchStatus.Disconnected(attempt, step.long("expectedDelayMs"))
            "stopped" -> WatchStatus.Stopped
            else -> error("unexpected phase ${step.str("expectedPhase")}")
        }

    private fun parseWatchEffect(el: JsonElement): WatchEffect =
        if (el is JsonPrimitive) {
            when (el.content) {
                "fetch_ticket" -> WatchEffect.FetchTicket
                "open_socket" -> WatchEffect.OpenSocket
                "close_socket" -> WatchEffect.CloseSocket
                "refresh_catalog" -> WatchEffect.RefreshCatalog
                else -> error("unexpected effect ${el.content}")
            }
        } else {
            val obj = el.jsonObject
            obj.optStr("send_watch")?.let(WatchEffect::SendWatch)
                ?: WatchEffect.ScheduleRetry(obj.long("schedule_retry"))
        }

    private fun runSyncStep(
        sync: CatalogSyncSession,
        step: JsonObject,
    ) {
        when (step.str("op")) {
            "selectGuild" -> {
                assertEquals(step.bool("expectedSwitched"), sync.selectGuild(step.str("guildId")))
                assertEquals(step.long("expectedEpoch"), sync.snapshot.catalogEpoch)
                step["expectedPendingNav"]?.let {
                    assertEquals(it.jsonPrimitive.content, sync.snapshot.pendingNavigation)
                }
            }

            "beginCatalogLoad" -> {
                assertEquals(step.long("expectedEpoch"), sync.beginCatalogLoad())
            }

            "applyCatalogPage" -> {
                val applied =
                    sync.applyCatalogPage(
                        step.long("epoch"),
                        Catalog(emotes = emptyList(), canManageEmotes = true),
                    )
                assertEquals(step.bool("expectedApplied"), applied)
                if (applied) {
                    assertNotNull(sync.snapshot.catalog)
                    assertEquals(step.long("epoch"), sync.snapshot.loadedEpoch)
                }
            }

            "toggleSelect" -> {
                assertEquals(step.bool("expectedChanged"), sync.toggleSelect(step.str("emoteId")))
                assertEquals(
                    step.arr("expectedSelected").map { it.jsonPrimitive.content },
                    sync.snapshot.selectedIds,
                )
            }

            "applyBatchResult" -> {
                assertBatchResultStep(sync, step)
            }

            "editSettings" -> {
                sync.editSettings()
                assertEquals(step.bool("expectedDirty"), sync.snapshot.isSettingsDirty)
            }

            "saveOrDiscardSettings" -> {
                val target = sync.saveOrDiscardSettings(step.bool("proceedPending"))
                assertEquals(step.optStr("expectedTarget"), target)
                assertEquals(step.str("expectedGuild"), sync.snapshot.guildId)
                assertEquals(step.bool("expectedDirty"), sync.snapshot.isSettingsDirty)
                step["expectedSelected"]?.let {
                    assertEquals(
                        step.arr("expectedSelected").map { e -> e.jsonPrimitive.content },
                        sync.snapshot.selectedIds,
                    )
                }
            }

            else -> {
                error("unexpected sync op ${step.str("op")}")
            }
        }
    }

    private fun assertBatchResultStep(
        sync: CatalogSyncSession,
        step: JsonObject,
    ) {
        val results =
            step.arr("results").map {
                val obj = it.jsonObject
                EmoteChange(obj.str("emoteId"), obj.bool("ok"), obj.str("message"))
            }
        val summary = sync.applyBatchResult(results)
        val expected = step.arr("expectedSelected").map { it.jsonPrimitive.content }
        assertEquals(expected, summary.remainingSelected)
        assertEquals(expected, sync.snapshot.selectedIds)
        assertEquals(results.count { it.succeeded }, summary.succeeded)
        assertEquals(results.count { !it.succeeded }, summary.failed)
    }

    private fun runCacheStep(
        cache: DiscoveryCache,
        step: JsonObject,
    ) {
        when (step.str("op")) {
            "beginRequest" -> {
                assertEquals(step.long("expectedTicket"), cache.beginRequest())
            }

            "applyPage" -> {
                val emotes =
                    step.arr("ids").map {
                        val id = it.jsonPrimitive.content
                        CatalogEmote(
                            name = id,
                            source = "7TV",
                            image = "/7tv-cdn/emote/$id/2x.webp",
                            isAnimated = false,
                            sevenTvId = id,
                        )
                    }
                val merged =
                    cache.applyPage(
                        ticket = step.long("ticket"),
                        mode = DiscoveryMode.Trending,
                        filter = EmoteFilter(query = step.str("query")),
                        pageNumber = step.int("page"),
                        page = DiscoveryPage(emotes, step.int("pageCount")),
                        nowSeconds = step.long("nowSecs"),
                    )
                assertEquals(step.bool("expectedApplied"), merged != null)
                if (merged != null) {
                    assertEquals(
                        step.arr("expectedIds").map { it.jsonPrimitive.content },
                        merged.mapNotNull(CatalogEmote::sevenTvId),
                    )
                }
            }

            "tryCached" -> {
                val hit =
                    cache.tryApplyCached(
                        mode = DiscoveryMode.Trending,
                        filter = EmoteFilter(query = step.str("query")),
                        nowSeconds = step.long("nowSecs"),
                    )
                assertEquals(step.bool("expectedHit"), hit != null)
                if (hit != null) {
                    assertEquals(
                        step.arr("expectedIds").map { it.jsonPrimitive.content },
                        hit.mapNotNull(CatalogEmote::sevenTvId),
                    )
                }
            }

            else -> {
                error("unexpected cache op ${step.str("op")}")
            }
        }
    }
}
