package io.github.mrewyorg.botge.app

import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.ui.Modifier
import androidx.lifecycle.compose.collectAsStateWithLifecycle
import io.github.mrewyorg.botge.login.LoginRoute

/**
 * The app's top level: the configuration error, the login screen or the signed-in app.
 *
 * @param container The app's services.
 * @param modifier Modifier for the current screen.
 */
@Composable
fun BotgeApp(
    container: AppContainer,
    modifier: Modifier = Modifier,
) {
    when (val setup = container.setup) {
        is AppSetup.Unconfigured -> {
            ConfigurationErrorScreen(setup.error, modifier)
        }

        is AppSetup.Ready -> {
            val isSignedIn by setup.session.isSignedIn.collectAsStateWithLifecycle()
            if (isSignedIn) {
                SignedInRoute(setup, container, modifier)
            } else {
                LoginRoute(setup, container, modifier)
            }
        }
    }
}
