package io.github.mrewyorg.botge.core.internal

import io.github.mrewyorg.botge.core.api.EmotePolicy
import io.github.mrewyorg.botge.core.settings.EmotePolicyOptions
import io.github.mrewyorg.botge.core.settings.GuildRole
import io.github.mrewyorg.botge.core.settings.VoiceChannel
import io.github.mrewyorg.botge.core.settings.VoiceOptions
import io.github.mrewyorg.botge.core.settings.VoiceSettings
import uniffi.botge_client_uniffi.EmoteSettingsResponse as FfiEmoteSettingsResponse
import uniffi.botge_client_uniffi.GuildEmotesPayload as FfiGuildEmotesPayload
import uniffi.botge_client_uniffi.GuildRole as FfiGuildRole
import uniffi.botge_client_uniffi.VoiceChannel as FfiVoiceChannel
import uniffi.botge_client_uniffi.VoiceSettings as FfiVoiceSettings
import uniffi.botge_client_uniffi.VoiceSettingsResponse as FfiVoiceSettingsResponse

internal fun FfiGuildEmotesPayload.toCore(): EmotePolicy =
    EmotePolicy(
        sevenTvSet = sevenTvSet,
        allowsEveryone = allowEveryone,
        allowedRoleIds = allowedRoles,
    )

internal fun EmotePolicy.toFfi(): FfiGuildEmotesPayload =
    FfiGuildEmotesPayload(
        sevenTvSet = sevenTvSet,
        allowEveryone = allowsEveryone,
        allowedRoles = allowedRoleIds,
    )

internal fun FfiVoiceSettingsResponse.toCore(): VoiceOptions =
    VoiceOptions(
        settings = voice.toCore(),
        channels = channels.map { it.toCore() },
    )

private fun FfiVoiceSettings.toCore(): VoiceSettings =
    VoiceSettings(
        channelId = channelId,
        isStatusEnabled = statusEnabled,
        status = statusEmoji,
    )

internal fun VoiceSettings.toFfi(): FfiVoiceSettings =
    FfiVoiceSettings(
        channelId = channelId,
        statusEnabled = isStatusEnabled,
        statusEmoji = status,
    )

private fun FfiVoiceChannel.toCore(): VoiceChannel = VoiceChannel(id = id, name = name)

internal fun FfiEmoteSettingsResponse.toCore(): EmotePolicyOptions =
    EmotePolicyOptions(
        policy =
            EmotePolicy(
                sevenTvSet = sevenTvSet,
                allowsEveryone = allowEveryone,
                allowedRoleIds = allowedRoles,
            ),
        roles = roles.map { it.toCore() },
    )

private fun FfiGuildRole.toCore(): GuildRole = GuildRole(id = id, name = name)
