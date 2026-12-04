package io.github.mrewyorg.botge.app

import androidx.lifecycle.ViewModel
import androidx.lifecycle.ViewModelProvider
import androidx.lifecycle.ViewModelStore
import androidx.lifecycle.ViewModelStoreOwner
import androidx.lifecycle.viewmodel.initializer
import androidx.lifecycle.viewmodel.viewModelFactory
import org.junit.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotSame
import kotlin.test.assertSame
import kotlin.test.assertTrue

class SignedInScopesTest {
    private val cleared = mutableListOf<String>()

    private class Probe(
        private val name: String,
        private val cleared: MutableList<String>,
    ) : ViewModel() {
        override fun onCleared() {
            cleared += name
        }
    }

    private fun ViewModelStoreOwner.probe(name: String): Probe =
        ViewModelProvider.create(
            this,
            viewModelFactory { initializer { Probe(name, cleared) } },
        )[name, Probe::class]

    @Test
    fun switchingServersEndsOnlyThePreviousServer() {
        val scopes = SignedInScopes()
        val first = scopes.server("1")
        first.probe("emotes-1")
        scopes.account.probe("servers")
        assertSame(first, scopes.server("1"))

        scopes.keepOnly("1")
        assertTrue(cleared.isEmpty())

        val second = scopes.server("2")
        second.probe("emotes-2")
        scopes.keepOnly("2")
        assertEquals(listOf("emotes-1"), cleared)
        assertNotSame(first, scopes.server("1"))
        assertEquals("2", second.guildId)
    }

    @Test
    fun logoutEndsEveryScope() {
        val scopes = SignedInScopes()
        val account = scopes.account
        account.probe("servers")
        scopes.server("1").probe("guess-1")

        scopes.endAll()

        assertEquals(setOf("servers", "guess-1"), cleared.toSet())
        assertNotSame(account, scopes.account)
        val status = scopes.server("1").status
        assertFalse(status.isPlayingGuess.value)
    }

    @Test
    fun endingTheActivityEndsEveryScope() {
        val scopes = SignedInScopes()
        scopes.account.probe("servers")
        val activity =
            object : ViewModelStoreOwner {
                override val viewModelStore = ViewModelStore()
            }
        ViewModelProvider.create(activity, viewModelFactory { initializer { scopes } })[
            SignedInScopes::class,
        ]

        activity.viewModelStore.clear()

        assertEquals(listOf("servers"), cleared)
    }
}
