package io.github.mrewyorg.botge.history

import io.github.mrewyorg.botge.app.AppSetup
import io.github.mrewyorg.botge.app.ServerStatus
import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.testing.TestContainer
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.ExperimentalCoroutinesApi
import kotlinx.coroutines.launch
import kotlinx.coroutines.test.StandardTestDispatcher
import kotlinx.coroutines.test.TestScope
import kotlinx.coroutines.test.UnconfinedTestDispatcher
import kotlinx.coroutines.test.advanceUntilIdle
import kotlinx.coroutines.test.resetMain
import kotlinx.coroutines.test.runTest
import kotlinx.coroutines.test.setMain
import org.junit.After
import org.junit.Before
import org.junit.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

@OptIn(ExperimentalCoroutinesApi::class)
class CatalogHistoryViewModelTest {
    private val dispatcher = StandardTestDispatcher()
    private val container = TestContainer(signedIn = true)
    private val status = ServerStatus()
    private var restoredCatalogs = 0
    private var signedOut = false

    @Before
    fun setMain() {
        Dispatchers.setMain(dispatcher)
    }

    @After
    fun resetMain() {
        Dispatchers.resetMain()
    }

    private fun TestScope.viewModel(): CatalogHistoryViewModel {
        val viewModel =
            CatalogHistoryViewModel(
                (container.setup as AppSetup.Ready).api,
                "9",
                onSignedOut = { signedOut = true },
                status = status,
            )
        backgroundScope.launch(UnconfinedTestDispatcher(testScheduler)) {
            status.catalogRestores.collect { restoredCatalogs++ }
        }
        advanceUntilIdle()
        return viewModel
    }

    @Test
    fun previewsAndRestoresARevision() =
        runTest(dispatcher) {
            container.transport.route("/catalog/history", 200, HISTORY)
            container.transport.route(
                "/catalog/history",
                200,
                HISTORY.replace("\"currentRevision\":5", "\"currentRevision\":6"),
            )
            container.transport.route("/catalog/history/preview", 200, PREVIEW)
            container.transport.route("/catalog/history/restore", 200, """{"currentRevision":6}""")
            val viewModel = viewModel()
            assertEquals(
                5,
                viewModel.uiState.value.history!!
                    .currentRevision,
            )

            viewModel.preview(2)
            advanceUntilIdle()
            val preview = viewModel.uiState.value.preview!!
            assertEquals(listOf("KEKW"), preview.added)

            viewModel.restore(preview)
            advanceUntilIdle()
            val state = viewModel.uiState.value
            assertEquals(6, state.restoredRevision)
            assertEquals(6, state.history!!.currentRevision)
            assertNull(state.preview)
            assertFalse(state.isBusy)
            assertEquals(1, restoredCatalogs)
        }

    @Test
    fun saysWhenTheHistoryCouldNotReloadAfterARestore() =
        runTest(dispatcher) {
            container.transport.route("/catalog/history", 200, HISTORY)
            container.transport.route("/catalog/history", 503, """{"message":"Busy."}""")
            container.transport.route("/catalog/history/preview", 200, PREVIEW)
            container.transport.route("/catalog/history/restore", 200, """{"currentRevision":6}""")
            val viewModel = viewModel()
            viewModel.preview(2)
            advanceUntilIdle()

            viewModel.restore(viewModel.uiState.value.preview!!)
            advanceUntilIdle()

            val state = viewModel.uiState.value
            assertTrue(state.needsReload)
            assertNull(state.history)
            assertEquals(6, state.restoredRevision)
        }

    @Test
    fun reportsFailuresAndSignsOut() =
        runTest(dispatcher) {
            container.transport.route("/catalog/history", 403, """{"message":"Admins only."}""")
            container.transport.route("/catalog/history", 401, """{"message":"Unknown token"}""")
            val viewModel = viewModel()
            assertEquals(ApiError.PermissionDenied("Admins only."), viewModel.uiState.value.failure)

            viewModel.refresh()
            advanceUntilIdle()
            assertTrue(signedOut)
            assertNull(viewModel.uiState.value.failure)
        }

    @Test
    fun waitsForUnsavedSettingsBeforeRestoring() =
        runTest(dispatcher) {
            container.transport.route("/catalog/history", 200, HISTORY)
            container.transport.route("/catalog/history/preview", 200, PREVIEW)
            val viewModel = viewModel()
            viewModel.preview(2)
            advanceUntilIdle()

            status.settingsChanged(hasChanges = true)
            advanceUntilIdle()
            assertTrue(viewModel.uiState.value.isRestoreBlocked)
            viewModel.restore(viewModel.uiState.value.preview!!)
            advanceUntilIdle()
            assertTrue(container.transport.sent("/catalog/history/restore").isEmpty())
            assertEquals(0, restoredCatalogs)

            status.settingsChanged(hasChanges = false)
            advanceUntilIdle()
            assertFalse(viewModel.uiState.value.isRestoreBlocked)
        }

    @Test
    fun ignoresRequestsWhileBusy() =
        runTest(dispatcher) {
            container.transport.route("/catalog/history", 200, HISTORY)
            val viewModel = viewModel()

            viewModel.refresh()
            viewModel.refresh()
            advanceUntilIdle()

            assertEquals(2, container.transport.sent("/catalog/history").size)
        }

    private companion object {
        const val HISTORY =
            """{"currentRevision":5,"revisions":[{"revision":5,"recordedAt":1700000000,""" +
                """"edit":{"type":"added","name":"KEKW"}}]}"""
        const val PREVIEW =
            """{"currentRevision":5,"targetRevision":2,"added":["KEKW"],"removed":[],""" +
                """"updated":[],"orderChanged":false,"currentSettings":{"allowEveryone":false,""" +
                """"allowedRoles":[]},"restoredSettings":{"allowEveryone":false,"allowedRoles":[]}}"""
    }
}
