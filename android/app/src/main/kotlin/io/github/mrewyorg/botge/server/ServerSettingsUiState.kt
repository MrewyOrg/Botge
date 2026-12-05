package io.github.mrewyorg.botge.server

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.settings.BorderColor
import io.github.mrewyorg.botge.core.settings.EmotePolicyOptions
import io.github.mrewyorg.botge.core.settings.VoiceOptions
import io.github.mrewyorg.botge.core.settings.isStatusValid
import io.github.mrewyorg.botge.core.settings.isValid
import io.github.mrewyorg.botge.core.settings.normalized

/**
 * What the server settings show: the saved values, the drafts and the request state.
 *
 * @property isAdministrator Whether the member administers the server, as Botge last confirmed.
 * @property voice Saved voice settings and channels; `null` until loaded or for members.
 * @property policy Saved emote policy and roles; `null` until loaded or for members.
 * @property border The saved border color, or `null` for none.
 * @property hasLoaded Whether the first load finished, successfully or not.
 * @property hasLoadedBorder Whether [border] holds a loaded value.
 * @property drafts The values being edited.
 * @property isLoading Whether a load is running.
 * @property isSaving Whether a save is running.
 * @property failure Why the last load failed, if it did.
 * @property message A note to show once.
 */
data class ServerSettingsUiState(
    val isAdministrator: Boolean,
    val voice: VoiceOptions? = null,
    val policy: EmotePolicyOptions? = null,
    val border: BorderColor? = null,
    val hasLoaded: Boolean = false,
    val hasLoadedBorder: Boolean = false,
    val drafts: ServerDrafts = ServerDrafts(),
    val isLoading: Boolean = false,
    val isSaving: Boolean = false,
    val failure: ApiError? = null,
    val message: ServerMessage? = null,
)

/** Whether the voice draft differs from the saved settings. */
val ServerSettingsUiState.isVoiceChanged: Boolean
    get() = voice?.let { drafts.voice.normalized != it.settings.normalized } ?: false

/** Whether the policy draft differs from the saved policy. */
val ServerSettingsUiState.isPolicyChanged: Boolean
    get() = policy?.let { drafts.policy.normalized != it.policy.normalized } ?: false

/** Whether the border draft differs from the saved border. */
val ServerSettingsUiState.isBorderChanged: Boolean
    get() = hasLoadedBorder && drafts.border != border

/** Whether any draft has unsaved changes. */
val ServerSettingsUiState.hasChanges: Boolean
    get() = isVoiceChanged || isPolicyChanged || isBorderChanged

/** Whether Save is available: there are valid changes and no save is running. */
val ServerSettingsUiState.canSave: Boolean
    get() = hasChanges && !isSaving && drafts.voice.isStatusValid && drafts.policy.isValid
