package io.github.mrewyorg.botge.servers

import android.content.Context
import androidx.core.content.edit
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asStateFlow

/**
 * Keeps the selected server ID in app preferences; it is not secret.
 *
 * @param context Any context; preferences are app-wide.
 */
class PreferencesServerSelection(
    context: Context,
) : ServerSelection {
    private val preferences = context.getSharedPreferences(FILE, Context.MODE_PRIVATE)

    private val selected = MutableStateFlow(preferences.getString(KEY, null))

    override val selectedId: StateFlow<String?> = selected.asStateFlow()

    override fun select(id: String) {
        preferences.edit { putString(KEY, id) }
        selected.value = id
    }

    override fun clear() {
        preferences.edit { remove(KEY) }
        selected.value = null
    }

    private companion object {
        /** The preferences file. */
        const val FILE = "botge"

        /** The key holding the selected server's ID. */
        const val KEY = "defaultGuildId"
    }
}
