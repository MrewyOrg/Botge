package io.github.mrewyorg.botge.server

import io.github.mrewyorg.botge.app.ServerStatus
import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.SharedGuild
import io.github.mrewyorg.botge.core.settings.BorderColor
import io.github.mrewyorg.botge.core.settings.MAX_ROLES
import io.github.mrewyorg.botge.testing.FakeTransport
import io.github.mrewyorg.botge.testing.SET_ID
import io.github.mrewyorg.botge.testing.TestContainer
import io.github.mrewyorg.botge.testing.routeSettings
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
class ServerSettingsViewModelTest {
    private val dispatcher = StandardTestDispatcher()
    private val container = TestContainer(signedIn = true)
    private val transport: FakeTransport = container.transport
    private var signedOut = false
    private val status = ServerStatus()

    @Before
    fun setMain() {
        Dispatchers.setMain(dispatcher)
    }

    @After
    fun resetMain() {
        Dispatchers.resetMain()
    }

    private fun TestScope.viewModel(isAdministrator: Boolean = true): ServerSettingsViewModel {
        val guild = SharedGuild("9", "Lounge", isAdministrator = isAdministrator)
        val viewModel =
            ServerSettingsViewModel(container.api, guild, { signedOut = true }, status)
        advanceUntilIdle()
        return viewModel
    }

    @Test
    fun loadsAndSavesOnlyChangedDrafts() =
        runTest(dispatcher) {
            transport.routeSettings()
            val viewModel = viewModel()
            val loaded = viewModel.uiState.value
            assertTrue(loaded.hasLoaded && loaded.isAdministrator)
            assertEquals("c1", loaded.drafts.voice.channelId)
            assertEquals(listOf("r1"), loaded.drafts.policy.allowedRoleIds)
            assertEquals(BorderColor(0xFF0000), loaded.drafts.borderPick)
            assertFalse(loaded.hasChanges)

            viewModel.editDrafts { it.copy(voice = it.voice.copy(channelId = "c2")) }
            viewModel.editDrafts { it.copy(borderPick = BorderColor(0x00FF00)) }
            assertTrue(viewModel.uiState.value.canSave)
            transport.route(
                "/settings/voice",
                200,
                """{"voice":{"channelId":"c2","statusEnabled":true,"statusEmoji":"🎮 Gaming"},""" +
                    """"channels":[]}""",
            )
            transport.route("/settings/border", 200, """{"color":"00FF00"}""")
            viewModel.save()
            advanceUntilIdle()

            val saved = viewModel.uiState.value
            assertEquals(ServerMessage.Saved, saved.message)
            assertFalse(saved.hasChanges)
            assertEquals(1, transport.sent("/settings/voice").size)
            assertEquals(1, transport.sent("/settings/border").size)
            assertTrue(transport.sent("/settings/emotes").isEmpty())
            viewModel.messageShown()
            assertNull(viewModel.uiState.value.message)
        }

    @Test
    fun keepsChangedDraftsOnReloadAndDiscardsThem() =
        runTest(dispatcher) {
            transport.routeSettings(border = "")
            val viewModel = viewModel()
            assertFalse(viewModel.uiState.value.drafts.isBorderEnabled)

            viewModel.editDrafts {
                it.copy(policy = it.policy.copy(allowsEveryone = true), isBorderEnabled = true)
            }
            viewModel.toggleRole("r2")
            viewModel.load()
            advanceUntilIdle()
            val reloaded = viewModel.uiState.value.drafts
            assertTrue(reloaded.policy.allowsEveryone && reloaded.isBorderEnabled)
            assertEquals(listOf("r1", "r2"), reloaded.policy.allowedRoleIds)

            viewModel.discardChanges()
            val discarded = viewModel.uiState.value
            assertFalse(discarded.hasChanges)
            assertEquals(SET_ID, discarded.drafts.policy.sevenTvSet)
        }

    @Test
    fun refusesInvalidDraftsAndFullRoleLists() =
        runTest(dispatcher) {
            transport.routeSettings()
            val viewModel = viewModel()

            viewModel.editDrafts { it.copy(voice = it.voice.copy(status = "x".repeat(200))) }
            assertFalse(viewModel.uiState.value.canSave)
            viewModel.save()
            viewModel.editDrafts { it.copy(policy = it.policy.copy(sevenTvSet = "nope")) }
            assertFalse(viewModel.uiState.value.canSave)
            viewModel.discardChanges()

            viewModel.editDrafts {
                it.copy(policy = it.policy.copy(allowedRoleIds = List(MAX_ROLES) { "x$it" }))
            }
            viewModel.toggleRole("r3")
            assertEquals(MAX_ROLES, viewModel.uiState.value.drafts.policy.allowedRoleIds.size)
            advanceUntilIdle()
            assertTrue(transport.sent("/settings/voice").isEmpty())
        }

    @Test
    fun membersLoadOnlyTheirBorder() =
        runTest(dispatcher) {
            transport.routeSettings()
            val state = viewModel(isAdministrator = false).uiState.value

            assertFalse(state.isAdministrator)
            assertNull(state.voice)
            assertTrue(transport.sent("/settings").isEmpty())
            assertEquals(BorderColor(0xFF0000), state.border)
        }

    @Test
    fun treatsDeniedAdministratorsAsMembers() =
        runTest(dispatcher) {
            transport.route("/settings", 403, """{"message":"Administrators only."}""")
            transport.routeSettings()
            val state = viewModel().uiState.value

            assertFalse(state.isAdministrator)
            assertNull(state.failure)
            assertTrue(state.hasLoadedBorder)
        }

    @Test
    fun reportsLoadFailures() =
        runTest(dispatcher) {
            transport.routeFailure("/settings/border/read")
            transport.routeSettings()
            val state = viewModel().uiState.value

            assertIs<ApiError.Network>(state.failure)
            assertFalse(state.hasLoadedBorder)
            assertTrue(state.hasLoaded)
        }

    @Test
    fun reportsSaveFailuresAndKeepsDrafts() =
        runTest(dispatcher) {
            transport.routeSettings()
            transport.route("/settings/emotes", 400, """{"message":"Unknown set."}""")
            val viewModel = viewModel()

            viewModel.editDrafts { it.copy(policy = it.policy.copy(allowsEveryone = true)) }
            viewModel.save()
            advanceUntilIdle()

            val state = viewModel.uiState.value
            assertEquals(ServerMessage.Failed(ApiError.Rejected("Unknown set.")), state.message)
            assertTrue(state.hasChanges && !state.isSaving)
        }

    @Test
    fun reportsUnsavedChangesAndReloadsAfterACatalogRestore() =
        runTest(dispatcher) {
            transport.routeSettings()
            val viewModel = viewModel()
            assertFalse(status.hasUnsavedSettings.value)

            viewModel.editDrafts { it.copy(voice = it.voice.copy(channelId = "c2")) }
            advanceUntilIdle()
            assertTrue(status.hasUnsavedSettings.value)
            viewModel.discardChanges()
            advanceUntilIdle()
            assertFalse(status.hasUnsavedSettings.value)

            status.catalogRestored()
            advanceUntilIdle()
            assertEquals(2, transport.sent("/settings/emotes/read").size)
            assertFalse(viewModel.uiState.value.isLoading)
        }

    @Test
    fun loadsTheAdministratorSettingsWhenTheRoleChanges() =
        runTest(dispatcher) {
            transport.routeSettings()
            val viewModel = viewModel(isAdministrator = false)
            assertTrue(transport.sent("/settings/emotes/read").isEmpty())

            viewModel.updateGuild(SharedGuild("9", "Lounge", isAdministrator = false))
            viewModel.updateGuild(SharedGuild("8", "Other", isAdministrator = true))
            advanceUntilIdle()
            assertTrue(transport.sent("/settings/emotes/read").isEmpty())

            viewModel.updateGuild(SharedGuild("9", "Lounge", isAdministrator = true))
            advanceUntilIdle()
            val state = viewModel.uiState.value
            assertTrue(state.isAdministrator)
            assertEquals("c1", state.drafts.voice.channelId)
        }

    @Test
    fun aNewerLoadReplacesOneStillRunning() =
        runTest(dispatcher) {
            transport.routeSettings()
            val viewModel = viewModel()

            viewModel.load()
            viewModel.load()
            advanceUntilIdle()

            assertFalse(viewModel.uiState.value.isLoading)
            assertEquals(2, transport.sent("/settings/border/read").size)
        }

    @Test
    fun signsOutWhenTheLoginExpires() =
        runTest(dispatcher) {
            transport.route("/settings/border/read", 401, """{"message":"Log in again."}""")
            transport.routeSettings()
            viewModel()
            assertTrue(signedOut)

            signedOut = false
            val viewModel = viewModel()
            viewModel.editDrafts { it.copy(isBorderEnabled = false) }
            transport.route("/settings/border", 401, """{"message":"Log in again."}""")
            viewModel.save()
            advanceUntilIdle()
            assertTrue(signedOut)
            assertNull(viewModel.uiState.value.message)
        }
}
