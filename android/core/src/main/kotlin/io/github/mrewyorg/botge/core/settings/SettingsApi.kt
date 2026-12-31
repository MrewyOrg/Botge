package io.github.mrewyorg.botge.core.settings

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.BotgeApi
import io.github.mrewyorg.botge.core.api.EmotePolicy
import io.github.mrewyorg.botge.core.internal.toCore
import io.github.mrewyorg.botge.core.internal.toFfi
import uniffi.botge_client_uniffi.GuildRequest
import uniffi.botge_client_uniffi.SaveBorderRequest
import uniffi.botge_client_uniffi.SaveEmoteSettingsRequest
import uniffi.botge_client_uniffi.SaveVoiceSettingsRequest
import uniffi.botge_client_uniffi.encodeGuildRequest
import uniffi.botge_client_uniffi.encodeSaveBorderRequest
import uniffi.botge_client_uniffi.encodeSaveEmoteSettingsRequest
import uniffi.botge_client_uniffi.encodeSaveVoiceSettingsRequest
import uniffi.botge_client_uniffi.parseBorderResponse
import uniffi.botge_client_uniffi.parseEmoteSettingsResponse
import uniffi.botge_client_uniffi.parseVoiceSettingsResponse

/**
 * Loads a server's voice settings and the channels Botge can join; administrators only.
 *
 * @param guildId The Discord server ID.
 * @return The saved settings and joinable channels.
 * @throws ApiError.PermissionDenied for non-administrators, and other [ApiError] cases.
 */
public suspend fun BotgeApi.voiceOptions(guildId: String): VoiceOptions =
    decodeCore {
        val body = encodeGuildRequest(GuildRequest(guildId))
        parseVoiceSettingsResponse(postJson("settings", body)).toCore()
    }

/**
 * Saves a server's voice settings; Botge applies them to Discord shortly afterwards.
 *
 * @param guildId The Discord server ID.
 * @param settings The new settings; the status text is normalized first.
 * @return The saved settings and joinable channels.
 * @throws ApiError.Rejected for invalid status text or a channel Botge cannot join, and other
 *   [ApiError] cases.
 */
public suspend fun BotgeApi.saveVoice(
    guildId: String,
    settings: VoiceSettings,
): VoiceOptions {
    if (!settings.isStatusValid) {
        throw ApiError.Rejected("The status can’t be longer than $MAX_STATUS_BYTES bytes.")
    }
    return decodeCore {
        val body =
            encodeSaveVoiceSettingsRequest(
                SaveVoiceSettingsRequest(guildId, settings.normalized.toFfi()),
            )
        parseVoiceSettingsResponse(postJson("settings/voice", body)).toCore()
    }
}

/**
 * Loads a server's emote feeds, manager policy and roles; administrators only.
 *
 * @param guildId The Discord server ID.
 * @return The saved policy and the server's roles.
 * @throws ApiError.PermissionDenied for non-administrators, and other [ApiError] cases.
 */
public suspend fun BotgeApi.emotePolicy(guildId: String): EmotePolicyOptions =
    decodeCore {
        val body = encodeGuildRequest(GuildRequest(guildId))
        parseEmoteSettingsResponse(postJson("settings/emotes/read", body)).toCore()
    }

/**
 * Replaces a server's emote feeds and manager policy.
 *
 * @param guildId The Discord server ID.
 * @param policy The new policy; it is normalized first.
 * @return The saved policy and the server's roles.
 * @throws ApiError.Rejected for an invalid policy, and other [ApiError] cases.
 */
public suspend fun BotgeApi.saveEmotePolicy(
    guildId: String,
    policy: EmotePolicy,
): EmotePolicyOptions {
    val normalized = policy.normalized
    if (!normalized.isValid) {
        throw ApiError.Rejected("Check the emote sources and roles.")
    }
    return decodeCore {
        val body =
            encodeSaveEmoteSettingsRequest(
                SaveEmoteSettingsRequest(guildId, normalized.toFfi()),
            )
        parseEmoteSettingsResponse(postJson("settings/emotes", body)).toCore()
    }
}

/**
 * Loads the signed-in user's emote border, which applies in every server.
 *
 * @param guildId Any server the user shares with Botge.
 * @return The border color, or `null` when the user has none.
 * @throws ApiError for failed, rejected or malformed requests.
 */
public suspend fun BotgeApi.borderColor(guildId: String): BorderColor? {
    val colorText =
        decodeCore {
            val body = encodeGuildRequest(GuildRequest(guildId))
            parseBorderResponse(postJson("settings/border/read", body)).color
        }
    return parseBorderColorOrThrow(colorText)
}

/**
 * Saves or clears the signed-in user's emote border.
 *
 * @param guildId Any server the user shares with Botge.
 * @param color The new color, or `null` for no border.
 * @return The saved color.
 * @throws ApiError for failed, rejected or malformed requests.
 */
public suspend fun BotgeApi.saveBorderColor(
    guildId: String,
    color: BorderColor?,
): BorderColor? {
    val colorText =
        decodeCore {
            val body = encodeSaveBorderRequest(SaveBorderRequest(guildId, color?.hex.orEmpty()))
            parseBorderResponse(postJson("settings/border", body)).color
        }
    return parseBorderColorOrThrow(colorText)
}

private fun parseBorderColorOrThrow(color: String): BorderColor? =
    if (color.isEmpty()) {
        null
    } else {
        BorderColor.parse(color) ?: throw ApiError.MalformedResponse
    }
