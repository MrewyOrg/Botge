package io.github.mrewyorg.botge.servers

import androidx.test.core.app.ApplicationProvider
import androidx.test.ext.junit.runners.AndroidJUnit4
import org.junit.Test
import org.junit.runner.RunWith
import kotlin.test.assertEquals
import kotlin.test.assertNull

@RunWith(AndroidJUnit4::class)
class PreferencesServerSelectionTest {
    @Test
    fun remembersTheSelectionAcrossInstances() {
        val context = ApplicationProvider.getApplicationContext<android.content.Context>()
        val selection = PreferencesServerSelection(context)
        assertNull(selection.selectedId.value)

        selection.select("42")

        assertEquals("42", PreferencesServerSelection(context).selectedId.value)
        selection.clear()
        assertNull(selection.selectedId.value)
        assertNull(PreferencesServerSelection(context).selectedId.value)
    }
}
