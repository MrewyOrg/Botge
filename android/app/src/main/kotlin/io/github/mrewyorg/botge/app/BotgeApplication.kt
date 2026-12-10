package io.github.mrewyorg.botge.app

import android.app.Application
import coil3.ImageLoader
import coil3.PlatformContext
import coil3.SingletonImageLoader
import coil3.gif.AnimatedImageDecoder
import coil3.network.okhttp.OkHttpNetworkFetcherFactory

/**
 * Creates the app's services once per process; Coil shares their HTTP client, sends the bearer
 * token with Guess round images and plays GIFs.
 */
class BotgeApplication :
    Application(),
    SingletonImageLoader.Factory {
    /** The production services, built on first use. */
    private val defaultContainer by lazy { DefaultAppContainer(this) }

    /** Services that UI tests install before starting an activity. */
    var containerOverride: AppContainer? = null

    /** The app's services. */
    val container: AppContainer
        get() = containerOverride ?: defaultContainer

    override fun newImageLoader(context: PlatformContext): ImageLoader {
        val client = (container as? DefaultAppContainer)?.imageHttpClient
        val builder =
            ImageLoader.Builder(context).components {
                // Animated WebP and GIF emotes play through Android's ImageDecoder.
                add(AnimatedImageDecoder.Factory())
                if (client != null) {
                    add(OkHttpNetworkFetcherFactory(callFactory = { client }))
                }
            }
        return builder.build()
    }
}
