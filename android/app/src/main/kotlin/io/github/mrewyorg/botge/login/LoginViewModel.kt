package io.github.mrewyorg.botge.login

import androidx.browser.auth.AuthTabIntent
import androidx.lifecycle.SavedStateHandle
import androidx.lifecycle.ViewModel
import androidx.lifecycle.viewModelScope
import io.github.mrewyorg.botge.core.auth.AuthSession
import io.github.mrewyorg.botge.core.auth.DiscordOAuth
import io.github.mrewyorg.botge.core.auth.LoginFailure
import io.github.mrewyorg.botge.core.auth.Pkce
import io.github.mrewyorg.botge.core.auth.SecretStoreException
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asStateFlow
import kotlinx.coroutines.flow.filterNotNull
import kotlinx.coroutines.flow.update
import kotlinx.coroutines.launch

/**
 * Runs Discord's login: opens the page, checks the redirect and exchanges the code.
 *
 * The PKCE verifier and `state` live in [savedState], so a login survives Android ending the
 * process while the browser is open.
 *
 * @param savedState Survives process death.
 * @param oauth Builds the login page URL and checks the redirect.
 * @param session Exchanges the code and keeps the tokens.
 * @param callbacks Redirects the activity received.
 */
class LoginViewModel(
    private val savedState: SavedStateHandle,
    private val oauth: DiscordOAuth,
    private val session: AuthSession,
    private val callbacks: LoginCallbacks,
) : ViewModel() {
    private val state = MutableStateFlow(LoginUiState(isSigningIn = savedState.contains(STATE_KEY)))

    /** Whether the code exchange is running, so returning to the app is not a cancellation. */
    private var isExchanging = false

    /** What the login screen shows. */
    val uiState: StateFlow<LoginUiState> = state.asStateFlow()

    /** The custom scheme Discord redirects to. */
    val redirectScheme: String
        get() = oauth.callbackScheme

    init {
        viewModelScope.launch {
            callbacks.latest.filterNotNull().collect { handleRedirect() }
        }
    }

    /**
     * Starts a login and returns the page to open in the browser.
     *
     * @return The Discord authorization URL.
     */
    fun start(): String {
        val pkce = Pkce.random()
        val requestState = Pkce.makeToken()
        savedState[VERIFIER_KEY] = pkce.verifier
        savedState[STATE_KEY] = requestState
        state.value = LoginUiState(isSigningIn = true)
        return oauth.authorizationUrl(pkce, requestState)
    }

    /** Reports that no browser could open the login page. */
    fun browserUnavailable() {
        clearPending()
        fail(LoginError.Discord(LoginFailure.BrowserUnavailable))
    }

    /**
     * Handles the Auth Tab result.
     *
     * A cancellation keeps the pending login: with a browser that lacks Auth Tabs, Discord's
     * redirect can reach the activity after the tab reports that it closed.
     *
     * @param resultCode An `AuthTabIntent.RESULT_*` code.
     * @param redirect The redirect URI for a successful result.
     */
    fun browserFinished(
        resultCode: Int,
        redirect: String?,
    ) {
        when {
            // The collector started in init handles the redirect, possibly before this returns.
            resultCode == AuthTabIntent.RESULT_OK && redirect != null -> {
                callbacks.deliver(redirect)
            }

            // A redirect from the intent filter is waiting.
            callbacks.latest.value != null -> {
                handleRedirect()
            }

            resultCode == AuthTabIntent.RESULT_CANCELED -> {
                if (!isExchanging && savedState.contains(STATE_KEY)) {
                    fail(LoginError.Discord(LoginFailure.Cancelled))
                }
            }

            else -> {
                clearPending()
                fail(LoginError.Discord(LoginFailure.MalformedResponse))
            }
        }
    }

    private fun handleRedirect() {
        val uri = callbacks.take()
        val verifier = savedState.get<String>(VERIFIER_KEY)
        val expectedState = savedState.get<String>(STATE_KEY)
        // Without a pending login, the redirect is stale, for example from an old browser tab.
        if (uri != null && verifier != null && expectedState != null) {
            try {
                exchange(oauth.authorizationCode(uri, expectedState), verifier)
            } catch (failure: LoginFailure) {
                clearPending()
                fail(LoginError.Discord(failure))
            }
        }
    }

    private fun exchange(
        code: String,
        verifier: String,
    ) {
        isExchanging = true
        viewModelScope.launch {
            try {
                session.signIn(code, Pkce(verifier))
                clearPending()
                state.update { it.copy(isSigningIn = false, error = null) }
            } catch (failure: LoginFailure) {
                clearPending()
                fail(LoginError.Discord(failure))
            } catch (_: SecretStoreException) {
                clearPending()
                fail(LoginError.Storage)
            } finally {
                isExchanging = false
            }
        }
    }

    private fun fail(error: LoginError) {
        state.value = LoginUiState(isSigningIn = false, error = error)
    }

    private fun clearPending() {
        savedState.remove<String>(VERIFIER_KEY)
        savedState.remove<String>(STATE_KEY)
    }

    private companion object {
        /** Saved-state key of the PKCE verifier. */
        const val VERIFIER_KEY = "login.verifier"

        /** Saved-state key of the OAuth `state`. */
        const val STATE_KEY = "login.state"
    }
}
