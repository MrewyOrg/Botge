package io.github.mrewyorg.botge.core.game

import okhttp3.OkHttpClient

/**
 * Opens WebSocket connections with OkHttp, which answers pings itself.
 *
 * @param client The shared OkHttp client.
 */
public class OkHttpSocketConnector(
    private val client: OkHttpClient,
) : SocketConnector {
    override fun connect(url: String): MessageSocket = OkHttpMessageSocket(client, url)
}
