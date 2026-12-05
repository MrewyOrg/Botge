package io.github.mrewyorg.botge.server

import io.github.mrewyorg.botge.core.api.EmotePolicy
import io.github.mrewyorg.botge.core.settings.BorderColor
import io.github.mrewyorg.botge.core.settings.EmotePolicyOptions
import io.github.mrewyorg.botge.core.settings.VoiceOptions
import io.github.mrewyorg.botge.core.settings.VoiceSettings

/**
 * Stores loaded voice settings and updates the draft unless the member changed it.
 *
 * @param options The saved settings, or `null` when unavailable.
 * @param replacingDraft Whether to overwrite a changed draft.
 * @return The new state.
 */
internal fun ServerSettingsUiState.withVoice(
    options: VoiceOptions?,
    replacingDraft: Boolean,
): ServerSettingsUiState {
    val draft =
        if (replacingDraft ||
            !isVoiceChanged
        ) {
            options?.settings ?: VoiceSettings()
        } else {
            drafts.voice
        }
    return copy(voice = options, drafts = drafts.copy(voice = draft))
}

/**
 * Stores a loaded emote policy and updates the draft unless the member changed it.
 *
 * @param options The saved policy, or `null` when unavailable.
 * @param replacingDraft Whether to overwrite a changed draft.
 * @return The new state.
 */
internal fun ServerSettingsUiState.withPolicy(
    options: EmotePolicyOptions?,
    replacingDraft: Boolean,
): ServerSettingsUiState {
    val draft =
        if (replacingDraft ||
            !isPolicyChanged
        ) {
            options?.policy ?: EmotePolicy()
        } else {
            drafts.policy
        }
    return copy(policy = options, drafts = drafts.copy(policy = draft))
}

/**
 * Stores the loaded border and updates the draft unless the member changed it. The picked color
 * is kept when the border is off, so turning it on again restores it.
 *
 * @param color The saved border, or `null` for none.
 * @param replacingDraft Whether to overwrite a changed draft.
 * @return The new state.
 */
internal fun ServerSettingsUiState.withBorder(
    color: BorderColor?,
    replacingDraft: Boolean,
): ServerSettingsUiState {
    val next =
        if (replacingDraft || !isBorderChanged) {
            drafts.copy(isBorderEnabled = color != null, borderPick = color ?: drafts.borderPick)
        } else {
            drafts
        }
    return copy(border = color, hasLoadedBorder = true, drafts = next)
}

/**
 * The drafts reset to the saved values.
 *
 * @return The drafts.
 */
internal fun ServerSettingsUiState.savedDrafts(): ServerDrafts {
    val reset = withVoice(voice, replacingDraft = true).withPolicy(policy, replacingDraft = true)
    val restored = if (hasLoadedBorder) reset.withBorder(border, replacingDraft = true) else reset
    return restored.drafts
}
