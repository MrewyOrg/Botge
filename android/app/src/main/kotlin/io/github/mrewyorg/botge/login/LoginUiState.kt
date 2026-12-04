package io.github.mrewyorg.botge.login

/**
 * What the login screen shows.
 *
 * @property isSigningIn Whether a login is in progress, so the button is disabled.
 * @property error The last failure, if any.
 */
data class LoginUiState(
    val isSigningIn: Boolean = false,
    val error: LoginError? = null,
)
