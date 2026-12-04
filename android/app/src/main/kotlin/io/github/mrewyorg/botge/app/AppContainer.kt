package io.github.mrewyorg.botge.app

import io.github.mrewyorg.botge.login.LoginCallbacks
import io.github.mrewyorg.botge.security.AdvancedProtectionStatus
import io.github.mrewyorg.botge.servers.ServerSelection

/** The app's long-lived services; tests replace the whole container. */
interface AppContainer {
    /** The deployment and the services built from it. */
    val setup: AppSetup

    /** Whether the device has Android Advanced Protection on. */
    val advancedProtection: AdvancedProtectionStatus

    /** The server the user picked. */
    val serverSelection: ServerSelection

    /** Login redirects that reached the app. */
    val loginCallbacks: LoginCallbacks
}
