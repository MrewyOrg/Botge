package io.github.mrewyorg.botge.core.auth

/** Why Discord login or token renewal failed, grouped by what the user can do about it. */
public sealed class LoginFailure : Exception() {
    /** Whether retrying the same action can succeed without other changes. */
    public open val isRetryable: Boolean = false

    /** The user closed the login page before it finished. */
    public data object Cancelled : LoginFailure()

    /**
     * Discord returned an OAuth error such as `access_denied`.
     *
     * @property reason The OAuth error code.
     */
    public data class Denied(
        val reason: String,
    ) : LoginFailure()

    /** The callback or token response was missing required values. */
    public data object MalformedResponse : LoginFailure()

    /** The network request failed before Discord answered. */
    public data object Network : LoginFailure() {
        override val isRetryable: Boolean = true
    }

    /** No browser could open the login page. */
    public data object BrowserUnavailable : LoginFailure() {
        override val isRetryable: Boolean = true
    }

    /** Discord rejected the code or refresh token; the user must log in again. */
    public data object Rejected : LoginFailure()

    /** The callback's `state` did not match the request, so the response was discarded. */
    public data object StateMismatch : LoginFailure()
}
