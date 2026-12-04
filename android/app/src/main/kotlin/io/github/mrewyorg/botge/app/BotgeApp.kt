package io.github.mrewyorg.botge.app

import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.saveable.rememberSaveable
import androidx.compose.runtime.setValue
import androidx.compose.ui.Modifier
import androidx.lifecycle.compose.collectAsStateWithLifecycle
import androidx.lifecycle.viewmodel.compose.LocalViewModelStoreOwner
import androidx.lifecycle.viewmodel.compose.viewModel
import io.github.mrewyorg.botge.login.LoginRoute

/**
 * The app's top level: the configuration error, the login screen or the signed-in app.
 *
 * The signed-in app keeps its view models in [scopes], which logout ends, so no server list, match
 * or draft of the old account reaches the next one; logout also clears the image caches.
 *
 * @param container The app's services.
 * @param modifier Modifier for the current screen.
 * @param scopes Owns the signed-in view models.
 */
@Composable
fun BotgeApp(
    container: AppContainer,
    modifier: Modifier = Modifier,
    scopes: SignedInScopes = viewModel(),
) {
    when (val setup = container.setup) {
        is AppSetup.Unconfigured -> {
            ConfigurationErrorScreen(setup.error, modifier)
        }

        is AppSetup.Ready -> {
            val isSignedIn by setup.session.isSignedIn.collectAsStateWithLifecycle()
            SignOutCleanup(isSignedIn, scopes, container)
            if (isSignedIn) {
                CompositionLocalProvider(LocalViewModelStoreOwner provides scopes.account) {
                    SignedInRoute(setup, container, modifier, scopes)
                }
            } else {
                LoginRoute(setup, container, modifier)
            }
        }
    }
}

/**
 * Ends the signed-in scopes and clears the caches once the user is signed out.
 *
 * @param isSignedIn Whether the user is signed in.
 * @param scopes Owns the signed-in view models.
 * @param container Clears the caches.
 */
@Composable
private fun SignOutCleanup(
    isSignedIn: Boolean,
    scopes: SignedInScopes,
    container: AppContainer,
) {
    var wasSignedIn by rememberSaveable { mutableStateOf(isSignedIn) }
    LaunchedEffect(isSignedIn) {
        if (wasSignedIn && !isSignedIn) {
            scopes.endAll()
            container.clearCaches()
        }
        wasSignedIn = isSignedIn
    }
}
