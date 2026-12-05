package io.github.mrewyorg.botge.core.settings

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.api.BotgeApi
import io.github.mrewyorg.botge.core.api.EmotePolicy
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put

/** The request field naming the server. */
private const val GUILD_ID = "guildId"

/** Encodes request objects. */
private val json = Json { encodeDefaults = true }

/**
 * Loads a server's voice settings and the channels Botge can join; administrators only.
 *
 * @param guildId The Discord server ID.
 * @return The saved settings and joinable channels.
 * @throws ApiError.PermissionDenied for non-administrators, and other [ApiError] cases.
 */
public suspend fun BotgeApi.voiceOptions(guildId: String): VoiceOptions =
    post("settings", guildBody(guildId), VoiceOptions.serializer())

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
    val body =
        buildJsonObject {
            put(GUILD_ID, guildId)
            put("voice", json.encodeToJsonElement(VoiceSettings.serializer(), settings.normalized))
        }
    return post("settings/voice", body, VoiceOptions.serializer())
}

/**
 * Loads a server's emote feeds, manager policy and roles; administrators only.
 *
 * @param guildId The Discord server ID.
 * @return The saved policy and the server's roles.
 * @throws ApiError.PermissionDenied for non-administrators, and other [ApiError] cases.
 */
public suspend fun BotgeApi.emotePolicy(guildId: String): EmotePolicyOptions =
    post("settings/emotes/read", guildBody(guildId), PolicyResponse.serializer()).options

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
    val body =
        buildJsonObject {
            put(GUILD_ID, guildId)
            put("emotes", json.encodeToJsonElement(EmotePolicy.serializer(), normalized))
        }
    return post("settings/emotes", body, PolicyResponse.serializer()).options
}

/**
 * Loads the signed-in user's emote border, which applies in every server.
 *
 * @param guildId Any server the user shares with Botge.
 * @return The border color, or `null` when the user has none.
 * @throws ApiError for failed, rejected or malformed requests.
 */
public suspend fun BotgeApi.borderColor(guildId: String): BorderColor? =
    post("settings/border/read", guildBody(guildId), BorderResponse.serializer()).borderColor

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
    val body =
        buildJsonObject {
            put(GUILD_ID, guildId)
            put("color", color?.hex.orEmpty())
        }
    return post("settings/border", body, BorderResponse.serializer()).borderColor
}

private fun guildBody(guildId: String): JsonObject = buildJsonObject { put(GUILD_ID, guildId) }
