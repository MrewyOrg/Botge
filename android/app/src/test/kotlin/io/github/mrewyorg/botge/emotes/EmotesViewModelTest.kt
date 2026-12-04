package io.github.mrewyorg.botge.emotes

import io.github.mrewyorg.botge.app.AppSetup
import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.Catalog
import io.github.mrewyorg.botge.core.api.EmoteAction
import io.github.mrewyorg.botge.core.api.MAX_BATCH
import io.github.mrewyorg.botge.core.discovery.DiscoveryMode
import io.github.mrewyorg.botge.core.discovery.SevenTvDiscovery
import io.github.mrewyorg.botge.core.emotes.EmoteFilter
import io.github.mrewyorg.botge.core.emotes.MotionFilter
import io.github.mrewyorg.botge.core.net.HttpRequest
import io.github.mrewyorg.botge.testing.TestContainer
import io.github.mrewyorg.botge.testing.catalogJson
import io.github.mrewyorg.botge.testing.discoveryJson
import io.github.mrewyorg.botge.testing.emote
import io.github.mrewyorg.botge.testing.pageBody
import io.github.mrewyorg.botge.testing.sevenTvId
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.ExperimentalCoroutinesApi
import kotlinx.coroutines.test.StandardTestDispatcher
import kotlinx.coroutines.test.TestScope
import kotlinx.coroutines.test.advanceUntilIdle
import kotlinx.coroutines.test.resetMain
import kotlinx.coroutines.test.runTest
import kotlinx.coroutines.test.setMain
import org.junit.After
import org.junit.Before
import org.junit.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

@OptIn(ExperimentalCoroutinesApi::class)
class EmotesViewModelTest {
    private val dispatcher = StandardTestDispatcher()
    private val container = TestContainer(signedIn = true)
    private var signedOut = false
    private val catalog =
        listOf(emote(1, "KEKW", isAdded = true), emote(2, "PepeDance"), emote(3, "Clap"))

    @Before
    fun setMain() {
        Dispatchers.setMain(dispatcher)
    }

    @After
    fun resetMain() {
        Dispatchers.resetMain()
    }

    private fun TestScope.viewModel(): EmotesViewModel {
        val viewModel =
            EmotesViewModel(
                (container.setup as AppSetup.Ready).api,
                SevenTvDiscovery(container.sevenTv),
                "9",
                onSignedOut = { signedOut = true },
            )
        advanceUntilIdle()
        return viewModel
    }

    private val sevenTvPages: List<Int>
        get() =
            container.sevenTv.requests.map { request: HttpRequest ->
                Regex("\"page\":(\\d+),")
                    .find(request.body!!.decodeToString())!!
                    .groupValues[1]
                    .toInt()
            }

    private fun routeSevenTv(
        pages: Int,
        perPage: Int = 3,
    ) {
        for (page in 1..pages) {
            val first = (page - 1) * perPage + 100
            container.sevenTv.route(
                "gql",
                200,
                discoveryJson(first until first + perPage, pages),
                pageBody(page),
            )
        }
    }

    @Test
    fun loadsAndFiltersTheCatalog() =
        runTest(dispatcher) {
            container.transport.route("/catalog", 200, catalogJson(catalog))
            val viewModel = viewModel()

            assertEquals(
                listOf("KEKW", "PepeDance", "Clap"),
                viewModel.uiState.value.emotes
                    .map { it.name },
            )
            assertEquals(
                """{"guildId":"9"}""",
                container.transport
                    .sent("/catalog")
                    .single()
                    .body!!
                    .decodeToString(),
            )

            viewModel.updateFilter(EmoteFilter(query = "pe"))
            assertEquals(
                listOf("PepeDance"),
                viewModel.uiState.value.emotes
                    .map { it.name },
            )
            viewModel.updateFilter(EmoteFilter(showsOnlyAdded = true))
            assertEquals(
                listOf("KEKW"),
                viewModel.uiState.value.emotes
                    .map { it.name },
            )
            assertTrue(container.sevenTv.requests.isEmpty())
        }

    @Test
    fun loadsEveryRankingPageAsTheGridAsks() =
        runTest(dispatcher) {
            container.transport.route("/catalog", 200, catalogJson(catalog))
            routeSevenTv(pages = 3)
            val viewModel = viewModel()

            viewModel.selectSource(EmotesSource.Trending)
            advanceUntilIdle()
            assertEquals(3, viewModel.uiState.value.emotes.size)
            assertTrue(
                viewModel.uiState.value.discovery!!
                    .hasMore,
            )

            repeat(4) {
                viewModel.pages.loadMore()
                advanceUntilIdle()
            }

            val state = viewModel.uiState.value
            assertEquals(listOf(1, 2, 3), sevenTvPages)
            assertEquals(9, state.emotes.size)
            assertEquals(3, state.discovery!!.page)
            assertFalse(state.discovery!!.hasMore)
            assertTrue(
                state.emotes
                    .first()
                    .composeToken!!
                    .startsWith("7tv:"),
            )
        }

    @Test
    fun keepsLoadingWhenAPageAddsNothingNew() =
        runTest(dispatcher) {
            container.transport.route("/catalog", 200, catalogJson(catalog))
            container.sevenTv.route("gql", 200, discoveryJson(100..102, 3), pageBody(1))
            container.sevenTv.route("gql", 200, discoveryJson(100..102, 3), pageBody(2))
            container.sevenTv.route("gql", 200, discoveryJson(103..105, 3), pageBody(3))
            val viewModel = viewModel()
            viewModel.selectSource(EmotesSource.Top)
            advanceUntilIdle()

            viewModel.pages.loadMore()
            advanceUntilIdle()

            assertEquals(listOf(1, 2, 3), sevenTvPages)
            assertEquals(6, viewModel.uiState.value.emotes.size)
        }

    @Test
    fun keepsEachRankingAndSearchesAfterTypingPauses() =
        runTest(dispatcher) {
            container.transport.route("/catalog", 200, catalogJson(catalog))
            routeSevenTv(pages = 1)
            val viewModel = viewModel()
            viewModel.selectSource(EmotesSource.Trending)
            advanceUntilIdle()
            viewModel.selectSource(EmotesSource.Server)
            viewModel.selectSource(EmotesSource.Trending)
            advanceUntilIdle()
            assertEquals(1, container.sevenTv.requests.size)

            viewModel.updateFilter(EmoteFilter(query = "p"))
            viewModel.updateFilter(EmoteFilter(query = "pe"))
            advanceUntilIdle()
            viewModel.updateFilter(EmoteFilter(query = "pe", motion = MotionFilter.Static))
            advanceUntilIdle()

            val bodies = container.sevenTv.requests.map { it.body!!.decodeToString() }
            assertEquals(3, bodies.size)
            assertTrue("\"query\":\"pe\"" in bodies[1])
            assertTrue("\"animated\":false" in bodies[2])
            assertEquals(
                EmoteFilter(),
                viewModel.uiState.value.filters[EmotesSource.Server] ?: EmoteFilter(),
            )
        }

    @Test
    fun retriesAFailedPageOnlyWhenAsked() =
        runTest(dispatcher) {
            container.transport.route("/catalog", 200, catalogJson(catalog))
            container.sevenTv.route("gql", 200, discoveryJson(100..102, 2), pageBody(1))
            container.sevenTv.route("gql", 502, "", pageBody(2))
            container.sevenTv.route("gql", 200, discoveryJson(103..105, 2), pageBody(2))
            val viewModel = viewModel()
            viewModel.selectSource(EmotesSource.Trending)
            advanceUntilIdle()

            viewModel.pages.loadMore()
            advanceUntilIdle()
            val failure =
                viewModel.uiState.value.discovery!!
                    .failure
            assertIs<ApiError.Unavailable>(failure)
            viewModel.pages.loadMore()
            advanceUntilIdle()
            assertEquals(listOf(1, 2), sevenTvPages)

            viewModel.retry()
            advanceUntilIdle()
            assertEquals(listOf(1, 2, 2), sevenTvPages)
            assertEquals(6, viewModel.uiState.value.emotes.size)
        }

    @Test
    fun refreshReloadsTheCatalogAndTheFirstPage() =
        runTest(dispatcher) {
            container.transport.route("/catalog", 200, catalogJson(catalog))
            routeSevenTv(pages = 2)
            val viewModel = viewModel()
            viewModel.selectSource(EmotesSource.Top)
            advanceUntilIdle()
            viewModel.pages.loadMore()
            advanceUntilIdle()

            viewModel.refresh()
            advanceUntilIdle()

            assertEquals(2, container.transport.sent("/catalog").size)
            assertEquals(listOf(1, 2, 1), sevenTvPages)
            assertEquals(
                1,
                viewModel.uiState.value.discovery!!
                    .page,
            )
        }

    @Test
    fun addsAndRemovesEmotes() =
        runTest(dispatcher) {
            container.transport.route("/catalog", 200, catalogJson(catalog))
            container.transport.route("/emotes", 200, """{"message":"Added Clap."}""")
            container.transport.route("/emotes/remove", 404, """{"message":"Not added."}""")
            val viewModel = viewModel()

            viewModel.change(catalog[2], EmoteAction.Add)
            advanceUntilIdle()
            assertEquals(EmotesMessage.Saved("Added Clap."), viewModel.uiState.value.message)
            assertEquals(2, container.transport.sent("/catalog").size)
            viewModel.messageShown()
            assertNull(viewModel.uiState.value.message)

            viewModel.change(catalog[0], EmoteAction.Remove)
            advanceUntilIdle()
            assertEquals(
                EmotesMessage.Failed(ApiError.NotFound("Not added.")),
                viewModel.uiState.value.message,
            )
            assertEquals(2, container.transport.sent("/catalog").size)
        }

    @Test
    fun batchesSelectedEmotesAndKeepsFailuresSelected() =
        runTest(dispatcher) {
            container.transport.route("/catalog", 200, catalogJson(catalog))
            container.transport.route(
                "/emotes/batch",
                200,
                """[{"emoteId":"${sevenTvId(1)}","ok":false,"message":"Locked."}]""",
            )
            container.transport.route("/emotes/batch", 200, "[]")
            val viewModel = viewModel()
            viewModel.setSelecting(true)
            viewModel.toggleSelection(catalog[0])
            viewModel.toggleSelection(catalog[1])
            viewModel.toggleSelection(catalog[1])
            assertEquals(listOf(sevenTvId(1)), viewModel.uiState.value.selectedIds)

            viewModel.applySelection()
            advanceUntilIdle()
            assertEquals(
                EmotesMessage.BatchFailed(1, 1, "Locked."),
                viewModel.uiState.value.message,
            )
            assertTrue(viewModel.uiState.value.isSelecting)
            assertTrue(
                "\"action\":\"remove\"" in
                    container.transport
                        .sent("/emotes/batch")
                        .last()
                        .body!!
                        .decodeToString(),
            )

            viewModel.applySelection()
            advanceUntilIdle()
            assertEquals(
                EmotesMessage.BatchSaved(1, isRemoval = true),
                viewModel.uiState.value.message,
            )
            assertFalse(viewModel.uiState.value.isSelecting)
            viewModel.applySelection()
            assertEquals(2, container.transport.sent("/emotes/batch").size)
        }

    @Test
    fun limitsTheSelection() =
        runTest(dispatcher) {
            container.transport.route("/catalog", 200, catalogJson(catalog))
            val viewModel = viewModel()
            viewModel.setSelecting(true)

            (1..MAX_BATCH + 1).forEach { viewModel.toggleSelection(emote(it)) }
            viewModel.toggleSelection(emote(1).copy(sevenTvId = null))

            assertEquals(MAX_BATCH, viewModel.uiState.value.selectedIds.size)
            assertEquals(EmotesMessage.SelectionFull, viewModel.uiState.value.message)
            viewModel.setSelecting(false)
            assertTrue(
                viewModel.uiState.value.selectedIds
                    .isEmpty(),
            )
        }

    @Test
    fun reportsCatalogFailuresAndRetries() =
        runTest(dispatcher) {
            container.transport.route("/catalog", 503, """{"message":"Busy."}""")
            container.transport.route("/catalog", 200, catalogJson(catalog, canManage = false))
            val viewModel = viewModel()
            assertEquals(ApiError.Busy("Busy."), viewModel.uiState.value.catalogFailure)

            viewModel.retry()
            advanceUntilIdle()

            val state = viewModel.uiState.value
            assertNull(state.catalogFailure)
            assertFalse(state.canAdd(catalog[1]))
            assertFalse(state.canRemove(catalog[0]))
        }

    @Test
    fun signsOutWhenTheLoginExpires() =
        runTest(dispatcher) {
            container.transport.route("/catalog", 401, """{"message":"Unknown token"}""")
            container.transport.route("/emotes", 401, """{"message":"Unknown token"}""")
            val viewModel = viewModel()
            assertTrue(signedOut)

            signedOut = false
            viewModel.change(catalog[1], EmoteAction.Add)
            advanceUntilIdle()
            assertTrue(signedOut)
            assertNull(viewModel.uiState.value.message)
        }

    @Test
    fun knowsWhatEachEmoteAllows() {
        val state =
            EmotesUiState(
                catalog = Catalog(catalog, canManageEmotes = true),
                discoveries = mapOf(DiscoveryMode.Top to DiscoveryState(EmoteFilter())),
            )
        assertTrue(state.canRemove(catalog[0]))
        assertTrue(state.canSelect(catalog[0]))
        assertTrue(state.canAdd(catalog[1]))
        assertFalse(state.copy(source = EmotesSource.Top).canSelect(catalog[0]))
        assertFalse(state.canAdd(catalog[1].copy(sevenTvId = null)))
    }
}
