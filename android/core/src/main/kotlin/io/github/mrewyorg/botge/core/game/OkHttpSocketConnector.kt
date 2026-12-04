package io.github.mrewyorg.botge.core.game

import okhttp3.OkHttpClient
import kotlin.time.Duration
import kotlin.time.Duration.Companion.seconds
import kotlin.time.toJavaDuration

/** Seconds between the pings a connection sends by default. */
private const val PING_SECONDS = 15

/**
 * Opens WebSocket connections with OkHttp, which answers the server's pings itself.
 *
 * The connections also send their own pings, so a connection that silently stopped working, such
 * as after the device changed networks, fails within [pingInterval] instead of waiting forever.
 *
 * @param client The shared OkHttp client.
 * @param pingInterval How often to ping; a missing answer fails the connection.
 */
public class OkHttpSocketConnector(
    client: OkHttpClient,
    pingInterval: Duration = PING_SECONDS.seconds,
) : SocketConnector {
    /** The shared client with pings turned on. */
    internal val client: OkHttpClient =
        client.newBuilder().pingInterval(pingInterval.toJavaDuration()).build()

    override fun connect(url: String): MessageSocket = OkHttpMessageSocket(client, url)
}
