package io.github.mrewyorg.botge.login

import androidx.compose.runtime.Composable
import androidx.compose.ui.res.stringResource
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.auth.LoginFailure

/** The sentence the login screen shows for this error. */
val LoginError.userMessage: String
    @Composable
    get() =
        if (this is LoginError.Discord) {
            failure.userMessage
        } else {
            stringResource(R.string.login_error_storage)
        }

/** The sentence for a Discord login failure. */
private val LoginFailure.userMessage: String
    @Composable
    get() =
        when (this) {
            LoginFailure.Cancelled -> {
                stringResource(R.string.login_error_cancelled)
            }

            LoginFailure.BrowserUnavailable -> {
                stringResource(R.string.login_error_browser)
            }

            LoginFailure.MalformedResponse, LoginFailure.StateMismatch -> {
                stringResource(R.string.login_error_malformed)
            }

            is LoginFailure.Denied -> {
                stringResource(R.string.login_error_denied, reason)
            }

            LoginFailure.Rejected -> {
                stringResource(R.string.login_error_rejected)
            }

            LoginFailure.Network -> {
                stringResource(R.string.login_error_network)
            }
        }
