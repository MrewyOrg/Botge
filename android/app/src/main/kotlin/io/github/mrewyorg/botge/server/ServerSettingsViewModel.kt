package io.github.mrewyorg.botge.server

import androidx.lifecycle.ViewModel
import androidx.lifecycle.viewModelScope
import io.github.mrewyorg.botge.app.ServerStatus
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
import kotlinx.coroutines.Job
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
 * A catalog restore can change the emote policy, so the settings load again after one.
 *
 * @param api Calls Botge.
 * @param guild The server shown.
 * @param onSignedOut Logs out when Discord no longer accepts the login.
 * @param status Learns about unsaved changes and announces catalog restores.
 */
class ServerSettingsViewModel(
    private val api: BotgeApi,
    guild: SharedGuild,
    private val onSignedOut: () -> Unit,
    private val status: ServerStatus = ServerStatus(),
) : ViewModel() {
    private val guildId = guild.id
    private var knownGuild = guild
    private var loading: Job? = null
    private val state =
        MutableStateFlow(ServerSettingsUiState(isAdministrator = guild.isAdministrator))

    /** What the settings show. */
    val uiState: StateFlow<ServerSettingsUiState> = state.asStateFlow()

    init {
        load()
        viewModelScope.launch {
            state.collect { status.settingsChanged(it.hasChanges) }
        }
        viewModelScope.launch {
            status.catalogRestores.collect { load() }
        }
    }

    /**
     * Follows the member's roles when the server list reloads; a changed administrator role loads
     * the settings again.
     *
     * @param guild The same server, as last loaded.
     */
    fun updateGuild(guild: SharedGuild) {
        val previous = knownGuild
        if (guild.id != guildId || guild == previous) {
            return
        }
        knownGuild = guild
        if (guild.isAdministrator != previous.isAdministrator) {
            state.update { it.copy(isAdministrator = guild.isAdministrator) }
            load()
        }
    }

    /**
     * Loads or reloads everything, keeping drafts the member already changed. A load that is still
     * running is replaced, so its older answer cannot overwrite a newer one.
     */
    fun load() {
        loading?.cancel()
        state.update { it.copy(isLoading = true) }
        loading =
            viewModelScope.launch {
                val loaded = fetch(state.value.isAdministrator)
                if (loaded.isSignedOut) {
                    state.update { it.copy(isLoading = false, hasLoaded = true) }
                    onSignedOut()
                } else {
                    state.update { current ->
                        loaded.applyTo(current).copy(isLoading = false, hasLoaded = true)
                    }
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
            val saved = api.saveVoice(guildId, drafts.voice)
            state.update { it.withVoice(saved, replacingDraft = true) }
        }
        if (current.isPolicyChanged) {
            val saved = api.saveEmotePolicy(guildId, drafts.policy)
            state.update { it.withPolicy(saved, replacingDraft = true) }
        }
        if (current.isBorderChanged) {
            val saved = api.saveBorderColor(guildId, drafts.border)
            state.update { it.withBorder(saved, replacingDraft = true) }
        }
    }

    private suspend fun fetch(isAdministrator: Boolean): LoadedSettings =
        coroutineScope {
            val border = async { attempt { api.borderColor(guildId) } }
            val voice =
                async { attempt { if (isAdministrator) api.voiceOptions(guildId) else null } }
            val policy =
                async { attempt { if (isAdministrator) api.emotePolicy(guildId) else null } }
            LoadedSettings(border.await(), voice.await(), policy.await())
        }

    private fun LoadedSettings.applyTo(current: ServerSettingsUiState): ServerSettingsUiState {
        val failures =
            listOfNotNull(
                border.exceptionOrNull(),
                voice.exceptionOrNull(),
                policy.exceptionOrNull(),
            )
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
