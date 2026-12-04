package io.github.mrewyorg.botge.app

import android.app.Application
import coil3.ImageLoader
import coil3.PlatformContext
import coil3.SingletonImageLoader
import coil3.network.okhttp.OkHttpNetworkFetcherFactory

/** Creates the app's services once per process and shares the HTTP client with Coil. */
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
        val client = (container as? DefaultAppContainer)?.httpClient
        val builder = ImageLoader.Builder(context)
        if (client != null) {
            builder.components { add(OkHttpNetworkFetcherFactory(callFactory = { client })) }
        }
        return builder.build()
    }
}
