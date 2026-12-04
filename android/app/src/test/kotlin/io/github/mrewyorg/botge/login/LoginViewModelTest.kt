package io.github.mrewyorg.botge.login

import androidx.browser.auth.AuthTabIntent
import androidx.core.net.toUri
import androidx.lifecycle.SavedStateHandle
import androidx.test.ext.junit.runners.AndroidJUnit4
import io.github.mrewyorg.botge.core.auth.AuthSession
import io.github.mrewyorg.botge.core.auth.DiscordOAuth
import io.github.mrewyorg.botge.core.auth.LoginFailure
import io.github.mrewyorg.botge.core.auth.MemorySecretStore
import io.github.mrewyorg.botge.core.auth.SecretStore
import io.github.mrewyorg.botge.core.auth.SecretStoreException
import io.github.mrewyorg.botge.testing.APPLICATION_ID
import io.github.mrewyorg.botge.testing.FakeTransport
import io.github.mrewyorg.botge.testing.TOKENS_JSON
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.ExperimentalCoroutinesApi
import kotlinx.coroutines.test.UnconfinedTestDispatcher
import kotlinx.coroutines.test.resetMain
import kotlinx.coroutines.test.setMain
import org.junit.After
import org.junit.Before
import org.junit.Test
import org.junit.runner.RunWith
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

@OptIn(ExperimentalCoroutinesApi::class)
@RunWith(AndroidJUnit4::class)
class LoginViewModelTest {
    private val oauth = DiscordOAuth(APPLICATION_ID)
    private val transport = FakeTransport()
    private val savedState = SavedStateHandle()
    private val callbacks = LoginCallbacks()

    @Before
    fun setMain() {
        Dispatchers.setMain(UnconfinedTestDispatcher())
    }

    @After
    fun resetMain() {
        Dispatchers.resetMain()
    }

    private fun viewModel(store: SecretStore = MemorySecretStore()) =
        LoginViewModel(savedState, oauth, AuthSession(oauth, transport, store), callbacks)

    private fun redirectFor(
        url: String,
        code: String = "abc",
    ): String {
        val state = url.toUri().getQueryParameter("state")
        return "discord-$APPLICATION_ID:/authorize/callback?code=$code&state=$state"
    }

    @Test
    fun rejectedCodeShowsAnError() {
        val model = viewModel()
        transport.respond(400, """{"error":"invalid_grant"}""")

        val url = model.start()
        assertTrue(model.uiState.value.isSigningIn)
        model.browserFinished(AuthTabIntent.RESULT_OK, redirectFor(url))

        assertEquals(LoginError.Discord(LoginFailure.Rejected), model.uiState.value.error)
        assertFalse(model.uiState.value.isSigningIn)
    }

    @Test
    fun storageFailureShowsAnError() {
        val failing =
            object : SecretStore {
                override fun read(key: String): ByteArray? = null

                override fun write(
                    value: ByteArray,
                    key: String,
                ) = throw SecretStoreException("full")

                override fun delete(key: String) = Unit
            }
        val model = viewModel(failing)
        transport.respond(200, TOKENS_JSON)

        model.browserFinished(AuthTabIntent.RESULT_OK, redirectFor(model.start()))

        assertEquals(LoginError.Storage, model.uiState.value.error)
        assertTrue(LoginError.Storage.isRetryable)
    }

    @Test
    fun unexpectedResultsAndMissingBrowsersFail() {
        val model = viewModel()
        model.start()
        model.browserFinished(AuthTabIntent.RESULT_VERIFICATION_FAILED, null)
        assertEquals(LoginError.Discord(LoginFailure.MalformedResponse), model.uiState.value.error)

        model.start()
        model.browserUnavailable()
        assertEquals(LoginError.Discord(LoginFailure.BrowserUnavailable), model.uiState.value.error)
        assertTrue(
            model.uiState.value.error!!
                .isRetryable,
        )
    }

    @Test
    fun cancelWithoutPendingLoginChangesNothing() {
        val model = viewModel()

        model.browserFinished(AuthTabIntent.RESULT_CANCELED, null)

        assertNull(model.uiState.value.error)
    }

    @Test
    fun lateRedirectAfterCancelStillSignsIn() {
        val model = viewModel()
        transport.respond(200, TOKENS_JSON)
        val url = model.start()

        model.browserFinished(AuthTabIntent.RESULT_CANCELED, null)
        assertEquals(LoginUiState(), model.uiState.value, "a cancel is silent, as on iPhone")
        callbacks.deliver(redirectFor(url))

        assertNull(model.uiState.value.error)
        assertEquals(1, transport.requests.size)
    }

    @Test
    fun foreignRedirectsKeepThePendingLogin() {
        val model = viewModel()
        transport.respond(200, TOKENS_JSON)
        val url = model.start()
        val state = url.toUri().getQueryParameter("state")

        // Any app can open the redirect URI; these must neither fail nor end the login.
        callbacks.deliver("discord-$APPLICATION_ID:/authorize/callback?code=x&state=forged")
        callbacks.deliver("discord-$APPLICATION_ID:/other?code=x&state=$state")
        callbacks.deliver("discord-$APPLICATION_ID:/authorize/callback?error=access_denied")

        assertEquals(LoginUiState(isSigningIn = true), model.uiState.value)
        assertTrue(transport.requests.isEmpty())
        callbacks.deliver(redirectFor(url))
        assertTrue(
            "code=abc" in
                transport.requests
                    .single()
                    .body!!
                    .decodeToString(),
        )
        assertNull(model.uiState.value.error)
    }

    @Test
    fun answerToThisLoginEndsIt() {
        val model = viewModel()
        val url = model.start()
        val state = url.toUri().getQueryParameter("state")

        callbacks.deliver(
            "discord-$APPLICATION_ID:/authorize/callback?error=access_denied&state=$state",
        )

        val denied = LoginError.Discord(LoginFailure.Denied("access_denied"))
        assertEquals(denied, model.uiState.value.error)
        callbacks.deliver(redirectFor(url))
        assertTrue(transport.requests.isEmpty(), "the login is over")
    }

    @Test
    fun mismatchedAuthTabResultFails() {
        val model = viewModel()
        model.start()

        val forged = "discord-$APPLICATION_ID:/authorize/callback?code=x&state=forged"
        model.browserFinished(AuthTabIntent.RESULT_OK, forged)

        assertEquals(LoginError.Discord(LoginFailure.StateMismatch), model.uiState.value.error)
        assertFalse(model.uiState.value.isSigningIn)
        assertTrue(transport.requests.isEmpty())
    }

    @Test
    fun staleRedirectWithoutLoginIsIgnored() {
        viewModel()

        callbacks.deliver("discord-$APPLICATION_ID:/authorize/callback?code=a&state=b")

        assertTrue(transport.requests.isEmpty())
    }

    @Test
    fun loginSurvivesProcessDeath() {
        val url = viewModel().start()
        transport.respond(200, TOKENS_JSON)

        // A new view model with the same saved state stands in for the recreated process.
        callbacks.deliver(redirectFor(url))
        val restored = viewModel()

        assertEquals(1, transport.requests.size)
        assertNull(restored.uiState.value.error)
        assertEquals("discord-$APPLICATION_ID", restored.redirectScheme)
    }
}
