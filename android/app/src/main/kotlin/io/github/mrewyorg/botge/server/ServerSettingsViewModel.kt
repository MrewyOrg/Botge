package io.github.mrewyorg.botge.server

import androidx.lifecycle.ViewModel
import androidx.lifecycle.viewModelScope
import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.BotgeApi
import io.github.mrewyorg.botge.core.api.SharedGuild
import io.github.mrewyorg.botge.core.settings.borderColor
import io.github.mrewyorg.botge.core.settings.emotePolicy
import io.github.mrewyorg.botge.core.settings.saveBorderColor
import io.github.mrewyorg.botge.core.settings.saveEmotePolicy
import io.github.mrewyorg.botge.core.settings.saveVoice
import io.github.mrewyorg.botge.core.settings.toggling
import io.github.mrewyorg.botge.core.settings.voiceOptions
import kotlinx.coroutines.async
import kotlinx.coroutines.coroutineScope
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asStateFlow
import kotlinx.coroutines.flow.update
import kotlinx.coroutines.launch

/**
 * One server's voice settings and emote policy for administrators, and the member's own emote
 * border. Edits stay drafts until Save; a reload keeps drafts the member changed.
 *
 * @param api Calls Botge.
 * @param guild The server shown.
 * @param onSignedOut Logs out when Discord no longer accepts the login.
 */
class ServerSettingsViewModel(
    private val api: BotgeApi,
    private val guild: SharedGuild,
    private val onSignedOut: () -> Unit,
) : ViewModel() {
    private val state =
        MutableStateFlow(ServerSettingsUiState(isAdministrator = guild.isAdministrator))

    /** What the settings show. */
    val uiState: StateFlow<ServerSettingsUiState> = state.asStateFlow()

    init {
        load()
    }

    /** Loads or reloads everything, keeping drafts the member already changed. */
    fun load() {
        if (state.value.isLoading) {
            return
        }
        state.update { it.copy(isLoading = true) }
        viewModelScope.launch {
            val loaded = fetch(state.value.isAdministrator)
            state.update { current ->
                loaded.applyTo(current).copy(isLoading = false, hasLoaded = true)
            }
        }
    }

    /** Saves every changed draft, then reports the outcome. */
    fun save() {
        val current = state.value
        if (!current.canSave) {
            return
        }
        state.update { it.copy(isSaving = true) }
        viewModelScope.launch {
            val outcome =
                try {
                    saveChanges(current)
                    ServerMessage.Saved
                } catch (_: ApiError.SignedOut) {
                    onSignedOut()
                    null
                } catch (error: ApiError) {
                    ServerMessage.Failed(error)
                }
            state.update { it.copy(isSaving = false, message = outcome) }
        }
    }

    /** Restores every draft to the saved values. */
    fun discardChanges() {
        state.update { it.copy(drafts = it.savedDrafts()) }
    }

    /**
     * Changes the drafts.
     *
     * @param change Makes the new drafts from the current ones.
     */
    fun editDrafts(change: (ServerDrafts) -> ServerDrafts) {
        state.update { it.copy(drafts = change(it.drafts)) }
    }

    /**
     * Turns a manager role on or off, up to the limit; the picker disables further roles there.
     *
     * @param roleId The role to toggle.
     */
    fun toggleRole(roleId: String) {
        editDrafts { drafts ->
            drafts.policy.toggling(roleId)?.let { drafts.copy(policy = it) }
                ?: drafts
        }
    }

    /** Forgets the shown note. */
    fun messageShown() {
        state.update { it.copy(message = null) }
    }

    private suspend fun saveChanges(current: ServerSettingsUiState) {
        val drafts = current.drafts
        if (current.isVoiceChanged) {
            val saved = api.saveVoice(guild.id, drafts.voice)
            state.update { it.withVoice(saved, replacingDraft = true) }
        }
        if (current.isPolicyChanged) {
            val saved = api.saveEmotePolicy(guild.id, drafts.policy)
            state.update { it.withPolicy(saved, replacingDraft = true) }
        }
        if (current.isBorderChanged) {
            val saved = api.saveBorderColor(guild.id, drafts.border)
            state.update { it.withBorder(saved, replacingDraft = true) }
        }
    }

    private suspend fun fetch(isAdministrator: Boolean): LoadedSettings =
        coroutineScope {
            val border = async { attempt { api.borderColor(guild.id) } }
            val voice =
                async { attempt { if (isAdministrator) api.voiceOptions(guild.id) else null } }
            val policy =
                async { attempt { if (isAdministrator) api.emotePolicy(guild.id) else null } }
            LoadedSettings(border.await(), voice.await(), policy.await())
        }

    private fun LoadedSettings.applyTo(current: ServerSettingsUiState): ServerSettingsUiState {
        val failures =
            listOfNotNull(
                border.exceptionOrNull(),
                voice.exceptionOrNull(),
                policy.exceptionOrNull(),
            )
        if (failures.any { it is ApiError.SignedOut }) {
            onSignedOut()
            return current
        }
        var next = current
        border.onSuccess { next = next.withBorder(it, replacingDraft = false) }
        val denied = failures.any { it is ApiError.PermissionDenied }
        next =
            if (denied) {
                next
                    .copy(isAdministrator = false)
                    .withVoice(null, replacingDraft = true)
                    .withPolicy(null, replacingDraft = true)
            } else {
                next
                    .withVoice(voice.getOrNull(), replacingDraft = false)
                    .withPolicy(policy.getOrNull(), replacingDraft = false)
            }
        val failure = failures.firstOrNull { it !is ApiError.PermissionDenied } as? ApiError
        return next.copy(failure = failure)
    }
}
