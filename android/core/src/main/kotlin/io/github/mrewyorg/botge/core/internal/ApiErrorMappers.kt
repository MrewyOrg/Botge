package io.github.mrewyorg.botge.core.internal

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.net.HttpStatus
import uniffi.botge_client_uniffi.ApiErrorInfo
import uniffi.botge_client_uniffi.ApiErrorKind
import uniffi.botge_client_uniffi.BotgeCoreException

internal fun mapApiErrorInfo(
    status: Int,
    info: ApiErrorInfo,
): ApiError =
    when (info.kind) {
        ApiErrorKind.O_AUTH_EXPIRED -> ApiError.SignedOut
        ApiErrorKind.INVALID_INPUT, ApiErrorKind.CONFLICT -> ApiError.Rejected(info.message)
        ApiErrorKind.FORBIDDEN -> ApiError.PermissionDenied(info.message)
        ApiErrorKind.NOT_FOUND -> ApiError.NotFound(info.message)
        ApiErrorKind.RATE_LIMITED -> ApiError.Busy(info.message)
        ApiErrorKind.UNAVAILABLE -> unavailableError(status, info.message)
        ApiErrorKind.NETWORK -> ApiError.Network
        ApiErrorKind.MALFORMED -> ApiError.MalformedResponse
    }

private fun unavailableError(
    status: Int,
    message: String,
): ApiError =
    if (status == HttpStatus.SERVICE_UNAVAILABLE) {
        ApiError.Busy(message)
    } else {
        ApiError.Unavailable(message)
    }

internal fun BotgeCoreException.toCoreApiError(): ApiError =
    when (this) {
        is BotgeCoreException.Api -> mapApiErrorInfo(0, ApiErrorInfo(kind, detail))
        is BotgeCoreException.Malformed -> ApiError.MalformedResponse
        is BotgeCoreException.Validation -> ApiError.Rejected(detail)
        is BotgeCoreException.Token -> ApiError.SignedOut
        is BotgeCoreException.OAuthCallback -> ApiError.Rejected(detail)
    }
