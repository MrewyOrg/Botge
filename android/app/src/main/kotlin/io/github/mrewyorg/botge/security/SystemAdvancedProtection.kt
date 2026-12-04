package io.github.mrewyorg.botge.security

import android.content.Context
import android.os.Build
import android.security.advancedprotection.AdvancedProtectionManager
import androidx.annotation.RequiresApi
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asStateFlow

/**
 * Reads Advanced Protection from the system on Android 16 and later; earlier versions lack it.
 *
 * The callback stays registered for the life of the process, as Android's guide recommends; the
 * system removes it when the process ends.
 *
 * @param context Any context; the application context is kept.
 */
class SystemAdvancedProtection(
    context: Context,
) : AdvancedProtectionStatus {
    private val enabled = MutableStateFlow(false)

    override val isEnabled: StateFlow<Boolean> = enabled.asStateFlow()

    init {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.BAKLAVA) {
            observe(context.applicationContext)
        }
    }

    @RequiresApi(Build.VERSION_CODES.BAKLAVA)
    private fun observe(context: Context) {
        val manager = context.getSystemService(AdvancedProtectionManager::class.java) ?: return
        try {
            enabled.value = manager.isAdvancedProtectionEnabled
            manager.registerAdvancedProtectionCallback(context.mainExecutor, enabled::tryEmit)
        } catch (_: SecurityException) {
            // Without the query permission the app behaves as if protection were off.
            enabled.value = false
        }
    }
}
