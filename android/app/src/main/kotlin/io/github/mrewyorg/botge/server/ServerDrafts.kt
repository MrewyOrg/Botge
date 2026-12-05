package io.github.mrewyorg.botge.server

import io.github.mrewyorg.botge.core.api.EmotePolicy
import io.github.mrewyorg.botge.core.settings.BorderColor
import io.github.mrewyorg.botge.core.settings.VoiceSettings

/**
 * The settings the member is editing; they stay drafts until Save.
 *
 * @property voice The voice settings being edited.
 * @property policy The emote policy being edited.
 * @property isBorderEnabled Whether the edited border is on.
 * @property borderPick The edited border color, kept while the border is off.
 */
data class ServerDrafts(
    val voice: VoiceSettings = VoiceSettings(),
    val policy: EmotePolicy = EmotePolicy(),
    val isBorderEnabled: Boolean = false,
    val borderPick: BorderColor = BorderColor.WHITE,
)

/** The border the drafts describe. */
val ServerDrafts.border: BorderColor?
    get() = if (isBorderEnabled) borderPick else null
