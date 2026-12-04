package io.github.mrewyorg.botge.core.api

import io.github.mrewyorg.botge.core.net.HttpStatus

/** A Botge API request failed, grouped by what the app shows or does next. */
public sealed class ApiError : Exception() {
    /**
     * Botge is busy or Discord asked it to slow down; retrying shortly can succeed.
     *
     * @property explanation The explanation Botge sent.
     */
    public data class Busy(
        val explanation: String,
    ) : ApiError()

    /** The server answered with a body the app does not understand. */
    public data object MalformedResponse : ApiError()

    /** The request could not reach Botge. */
    public data object Network : ApiError()

    /**
     * The server or route does not exist, for example when the app API is disabled.
     *
     * @property explanation The explanation Botge sent.
     */
    public data class NotFound(
        val explanation: String,
    ) : ApiError()

    /**
     * The user lacks the permission the operation needs.
     *
     * @property explanation The explanation Botge sent.
     */
    public data class PermissionDenied(
        val explanation: String,
    ) : ApiError()

    /**
     * Botge rejected the request.
     *
     * @property explanation The explanation Botge sent.
     */
    public data class Rejected(
        val explanation: String,
    ) : ApiError()

    /** Discord no longer accepts the login; the user must log in again. */
    public data object SignedOut : ApiError()

    /**
     * Botge or Discord failed; retrying later can succeed.
     *
     * @property explanation The explanation Botge sent.
     */
    public data class Unavailable(
        val explanation: String,
    ) : ApiError()

    /** Classification of non-success answers. */
    public companion object {
        /**
         * Classifies a non-success answer by status code and the server's message.
         *
         * @param status The HTTP status code, outside 2xx and 401.
         * @param explanation The explanation Botge sent.
         * @return The matching error.
         */
        public fun from(
            status: Int,
            explanation: String,
        ): ApiError =
            when (status) {
                HttpStatus.FORBIDDEN -> PermissionDenied(explanation)
                HttpStatus.NOT_FOUND -> NotFound(explanation)
                HttpStatus.TOO_MANY_REQUESTS, HttpStatus.SERVICE_UNAVAILABLE -> Busy(explanation)
                in HttpStatus.CLIENT_ERROR -> Rejected(explanation)
                else -> Unavailable(explanation)
            }
    }
}
