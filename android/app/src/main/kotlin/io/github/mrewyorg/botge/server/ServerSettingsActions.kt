package io.github.mrewyorg.botge.server

import io.github.mrewyorg.botge.core.api.EmotePolicy
import io.github.mrewyorg.botge.core.settings.BorderColor
import io.github.mrewyorg.botge.core.settings.VoiceSettings

/**
 * What the server settings can ask for.
 *
 * @property onRefresh Reloads the saved settings.
 * @property onSave Saves the changed drafts.
 * @property onDiscard Restores the saved values.
 * @property onVoiceChange Replaces the voice draft.
 * @property onPolicyChange Replaces the policy draft.
 * @property onToggleRole Turns a manager role on or off.
 * @property onBorderEnabledChange Turns the border on or off.
 * @property onBorderPick Picks the border color.
 * @property onMessageShown Forgets the shown note.
 */
data class ServerSettingsActions(
    val onRefresh: () -> Unit = {},
    val onSave: () -> Unit = {},
    val onDiscard: () -> Unit = {},
    val onVoiceChange: (VoiceSettings) -> Unit = {},
    val onPolicyChange: (EmotePolicy) -> Unit = {},
    val onToggleRole: (String) -> Unit = {},
    val onBorderEnabledChange: (Boolean) -> Unit = {},
    val onBorderPick: (BorderColor) -> Unit = {},
    val onMessageShown: () -> Unit = {},
)
