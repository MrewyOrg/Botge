package io.github.mrewyorg.botge.login

import androidx.compose.foundation.layout.Column
import androidx.compose.material3.Text
import androidx.compose.ui.test.junit4.v2.createComposeRule
import androidx.compose.ui.test.onNodeWithText
import androidx.test.ext.junit.runners.AndroidJUnit4
import io.github.mrewyorg.botge.app.ConfigurationErrorScreen
import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.auth.LoginFailure
import io.github.mrewyorg.botge.core.config.ConfigurationError
import io.github.mrewyorg.botge.servers.userMessage
import org.junit.Rule
import org.junit.Test
import org.junit.runner.RunWith

/** Every error has a sentence, and Botge's own explanations win over the generic one. */
@RunWith(AndroidJUnit4::class)
class MessagesTest {
    @get:Rule
    val compose = createComposeRule()

    private val loginErrors =
        listOf(
            LoginError.Storage,
            LoginError.Discord(LoginFailure.Cancelled),
            LoginError.Discord(LoginFailure.BrowserUnavailable),
            LoginError.Discord(LoginFailure.MalformedResponse),
            LoginError.Discord(LoginFailure.StateMismatch),
            LoginError.Discord(LoginFailure.Denied("access_denied")),
            LoginError.Discord(LoginFailure.Rejected),
            LoginError.Discord(LoginFailure.Network),
        )

    private val apiErrors =
        listOf(
            ApiError.MalformedResponse,
            ApiError.Network,
            ApiError.SignedOut,
            ApiError.Busy(""),
            ApiError.NotFound("App API is disabled"),
            ApiError.PermissionDenied("Admins only"),
            ApiError.Rejected("Bad name"),
            ApiError.Unavailable("Discord failed"),
        )

    @Test
    fun everyConfigurationErrorHasAMessage() {
        compose.setContent {
            Column { ConfigurationError.entries.forEach { ConfigurationErrorScreen(it) } }
        }

        compose.onNodeWithText("Set botge.apiBaseUrl", substring = true).assertExists()
        compose.onNodeWithText("must be the numeric Discord", substring = true).assertExists()
    }

    @Test
    fun everyErrorHasAMessage() {
        compose.setContent {
            loginErrors.forEach { Text(it.userMessage) }
            apiErrors.forEach { Text(it.userMessage) }
        }

        compose.onNodeWithText("Discord did not allow the login (access_denied).").assertExists()
        val storage = "Your login could not be saved on this device. Try again."
        compose.onNodeWithText(storage).assertExists()
        compose.onNodeWithText("Botge could not complete the request.").assertExists()
        compose.onNodeWithText("Admins only").assertExists()
        compose.onNodeWithText("Your Discord login expired. Log in again.").assertExists()
    }
}
