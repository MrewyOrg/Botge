package io.github.mrewyorg.botge.login

import androidx.activity.compose.rememberLauncherForActivityResult
import androidx.browser.auth.AuthTabIntent
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.ui.Modifier
import androidx.lifecycle.compose.collectAsStateWithLifecycle
import androidx.lifecycle.createSavedStateHandle
import androidx.lifecycle.viewmodel.compose.viewModel
import androidx.lifecycle.viewmodel.initializer
import androidx.lifecycle.viewmodel.viewModelFactory
import io.github.mrewyorg.botge.app.AppContainer
import io.github.mrewyorg.botge.app.AppSetup
import io.github.mrewyorg.botge.core.auth.LoginFailure

/**
 * Connects the login screen to its view model and the browser.
 *
 * @param setup The configured services.
 * @param container The app's services.
 * @param modifier Modifier for the screen.
 * @param viewModel Runs the login.
 */
@Composable
fun LoginRoute(
    setup: AppSetup.Ready,
    container: AppContainer,
    modifier: Modifier = Modifier,
    viewModel: LoginViewModel =
        viewModel(
            factory =
                viewModelFactory {
                    initializer {
                        LoginViewModel(
                            createSavedStateHandle(),
                            setup.oauth,
                            setup.session,
                            container.loginCallbacks,
                        )
                    }
                },
        ),
) {
    val state by viewModel.uiState.collectAsStateWithLifecycle()
    val isAdvancedProtectionOn by container.advancedProtection.isEnabled
        .collectAsStateWithLifecycle()
    val launcher =
        rememberLauncherForActivityResult(
            AuthTabIntent.AuthenticateUserResultContract(),
        ) { result -> viewModel.browserFinished(result.resultCode, result.resultUri?.toString()) }
    LoginScreen(
        state = state,
        isAdvancedProtectionOn = isAdvancedProtectionOn,
        onContinue = {
            val url = viewModel.start()
            try {
                LoginBrowser.open(launcher, url, viewModel.redirectScheme)
            } catch (_: LoginFailure.BrowserUnavailable) {
                viewModel.browserUnavailable()
            }
        },
        modifier = modifier,
    )
}
