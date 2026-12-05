package io.github.mrewyorg.botge.login

import android.content.ActivityNotFoundException
import android.content.Intent
import androidx.activity.result.ActivityResultLauncher
import androidx.activity.result.contract.ActivityResultContract
import androidx.core.app.ActivityOptionsCompat
import androidx.test.ext.junit.runners.AndroidJUnit4
import io.github.mrewyorg.botge.core.auth.LoginFailure
import org.junit.Test
import org.junit.runner.RunWith
import kotlin.test.assertFailsWith

@RunWith(AndroidJUnit4::class)
class LoginBrowserTest {
    @Test
    fun reportsMissingBrowsers() {
        val launcher =
            object : ActivityResultLauncher<Intent>() {
                override val contract: ActivityResultContract<Intent, *>
                    get() = error("unused")

                override fun launch(
                    input: Intent,
                    options: ActivityOptionsCompat?,
                ): Unit = throw ActivityNotFoundException()

                override fun unregister() = Unit
            }

        assertFailsWith<LoginFailure.BrowserUnavailable> {
            LoginBrowser.open(launcher, "https://discord.com/oauth2/authorize", "discord-1")
        }
    }
}
