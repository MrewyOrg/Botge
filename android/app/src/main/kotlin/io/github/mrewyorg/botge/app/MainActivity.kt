package io.github.mrewyorg.botge.app

import android.content.Intent
import android.os.Bundle
import androidx.activity.ComponentActivity
import androidx.activity.compose.setContent
import androidx.activity.enableEdgeToEdge
import io.github.mrewyorg.botge.ui.BotgeTheme

/** The app's only activity; it also receives Discord's login redirect. */
class MainActivity : ComponentActivity() {
    private val container: AppContainer
        get() = (application as BotgeApplication).container

    override fun onCreate(savedInstanceState: Bundle?) {
        enableEdgeToEdge()
        super.onCreate(savedInstanceState)
        publishAppShortcuts(applicationContext)
        if (savedInstanceState == null) {
            deliverLoginRedirect(intent)
            deliverLaunchRequest(intent)
        }
        setContent {
            BotgeTheme {
                BotgeApp(container)
            }
        }
    }

    override fun onNewIntent(intent: Intent) {
        super.onNewIntent(intent)
        deliverLoginRedirect(intent)
        deliverLaunchRequest(intent)
    }

    private fun deliverLaunchRequest(intent: Intent) {
        LaunchRequest.from(intent.action)?.let(container.launchRequests::deliver)
    }

    private fun deliverLoginRedirect(intent: Intent) {
        val setup = container.setup as? AppSetup.Ready ?: return
        val uri = intent.data ?: return
        if (intent.action == Intent.ACTION_VIEW && uri.scheme == setup.oauth.callbackScheme) {
            container.loginCallbacks.deliver(uri.toString())
        }
    }
}
