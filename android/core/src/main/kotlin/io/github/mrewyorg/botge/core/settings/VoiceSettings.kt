package io.github.mrewyorg.botge.core.settings

import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable

/** Most UTF-8 bytes the voice status may use; the server enforces the same limit. */
public const val MAX_STATUS_BYTES: Int = 128

/**
 * One server's saved voice preference: the channel Botge joins and its status text.
 *
 * Clearing the channel or turning the status off keeps the text for later reuse, as in the
 * Activity.
 *
 * @property channelId The voice channel Botge stays in, or `null` to stay disconnected.
 * @property isStatusEnabled Whether Botge sets [status] as the voice channel status.
 * @property status The status text, kept while the status is off.
 */
@Serializable
public data class VoiceSettings(
    @SerialName("channelId") val channelId: String? = null,
    @SerialName("statusEnabled") val isStatusEnabled: Boolean = false,
    @SerialName("statusEmoji") val status: String? = null,
)

/** The settings with the status text trimmed, and blank text removed. */
public val VoiceSettings.normalized: VoiceSettings
    get() = copy(status = status?.trim()?.ifEmpty { null })

/** Whether the server accepts the status: at most [MAX_STATUS_BYTES] bytes, no control codes. */
public val VoiceSettings.isStatusValid: Boolean
    get() {
        val text = normalized.status ?: return true
        return text.toByteArray().size <= MAX_STATUS_BYTES && text.none(Char::isISOControl)
    }
