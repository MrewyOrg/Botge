package io.github.mrewyorg.botge.login

import io.github.mrewyorg.botge.core.auth.LoginFailure

/** Why the last login attempt failed. */
sealed interface LoginError {
    /** Whether trying again can succeed without other changes. */
    val isRetryable: Boolean

    /**
     * Discord, the browser or the network failed.
     *
     * @property failure The classified failure.
     */
    data class Discord(
        val failure: LoginFailure,
    ) : LoginError {
        override val isRetryable: Boolean
            get() = failure.isRetryable
    }

    /** The tokens could not be saved on the device. */
    data object Storage : LoginError {
        override val isRetryable: Boolean = true
    }
}
