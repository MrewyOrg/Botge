package io.github.mrewyorg.botge.core.internal

import uniffi.botge_client_uniffi.ActivityAccessToken
import uniffi.botge_client_uniffi.BotgeCoreException
import uniffi.botge_client_uniffi.NormalizedUrl
import uniffi.botge_client_uniffi.OAuthTokens
import uniffi.botge_client_uniffi.ServerUrlPolicy
import uniffi.botge_client_uniffi.WatchEvent
import uniffi.botge_client_uniffi.WatchTicket
import uniffi.botge_client_uniffi.isComposeToken
import uniffi.botge_client_uniffi.isValidBearerToken
import uniffi.botge_client_uniffi.normalizeApiBaseUrl
import uniffi.botge_client_uniffi.parseActivityAccessToken
import uniffi.botge_client_uniffi.parseDiscordTokenResponse
import uniffi.botge_client_uniffi.parseWatchEvent
import uniffi.botge_client_uniffi.parseWatchTicket
import uniffi.botge_client_uniffi.validateOauthCallback

internal object CoreParityBridge {
    fun isValidBearer(raw: String): Boolean = isValidBearerToken(raw)

    fun isValidComposeToken(token: String): Boolean = isComposeToken(token)

    fun normalizeExtensionUrl(raw: String): NormalizedUrl? =
        try {
            normalizeApiBaseUrl(raw, ServerUrlPolicy.EXTENSION_USER_INPUT)
        } catch (_: BotgeCoreException) {
            null
        }

    fun parseTokenResponse(
        status: Int,
        body: String,
        nowSecs: Long,
    ): OAuthTokens =
        parseDiscordTokenResponse(
            status.toUShort(),
            body,
            nowSecs.coerceAtLeast(0L).toULong(),
        )

    fun parseActivityToken(
        status: Int,
        body: String,
        nowMs: Long,
    ): ActivityAccessToken =
        parseActivityAccessToken(
            status.toUShort(),
            body,
            nowMs.coerceAtLeast(0L).toULong(),
        )

    fun validateCallback(
        redirectUrl: String,
        expectedState: String,
    ): String = validateOauthCallback(redirectUrl, expectedState)

    fun decodeWatchTicket(raw: String): WatchTicket = parseWatchTicket(raw)

    fun decodeWatchEvent(raw: String): WatchEvent = parseWatchEvent(raw)
}
