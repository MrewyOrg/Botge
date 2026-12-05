package io.github.mrewyorg.botge.login

import android.content.ActivityNotFoundException
import android.content.Intent
import androidx.activity.result.ActivityResultLauncher
import androidx.browser.auth.AuthTabIntent
import androidx.core.net.toUri
import io.github.mrewyorg.botge.core.auth.LoginFailure

/**
 * Opens Discord's login page in an Auth Tab, Android's counterpart of the iPhone's login sheet.
 *
 * Like the iPhone app, Botge never shows the page in its own web view: the user's browser keeps
 * Discord's passkeys and password manager and applies protections such as Advanced Protection's
 * hardened browsing. The app asks for an ephemeral tab, as on iPhone, so that no Discord cookies
 * outlive the login, but only browsers that support ephemeral browsing honor it; others share
 * the browser's own Discord session. Browsers without Auth Tab support open a Custom Tab
 * instead, and the redirect then arrives through the activity's intent filter.
 */
object LoginBrowser {
    /**
     * Opens [url] and returns Discord's redirect to [launcher].
     *
     * @param launcher Receives the Auth Tab result.
     * @param url The Discord authorization URL.
     * @param redirectScheme The custom scheme Discord redirects to.
     * @throws LoginFailure.BrowserUnavailable when no browser can open it.
     */
    fun open(
        launcher: ActivityResultLauncher<Intent>,
        url: String,
        redirectScheme: String,
    ) {
        val intent = AuthTabIntent.Builder().setEphemeralBrowsingEnabled(true).build()
        try {
            intent.launch(launcher, url.toUri(), redirectScheme)
        } catch (_: ActivityNotFoundException) {
            throw LoginFailure.BrowserUnavailable
        }
    }
}
