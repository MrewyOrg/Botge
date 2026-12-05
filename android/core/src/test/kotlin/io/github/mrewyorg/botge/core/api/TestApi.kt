package io.github.mrewyorg.botge.core.api

import io.github.mrewyorg.botge.core.auth.AuthSession
import io.github.mrewyorg.botge.core.auth.DiscordOAuth
import io.github.mrewyorg.botge.core.auth.MemorySecretStore
import io.github.mrewyorg.botge.core.auth.OAuthTokens
import io.github.mrewyorg.botge.core.net.HttpTransport
import kotlinx.serialization.json.Json
import java.time.Instant

/** The base URL test clients call. */
const val TEST_BASE_URL = "https://botge.test/app/v1"

/**
 * A client signed in with a fresh token, calling [TEST_BASE_URL] through [transport].
 *
 * @param transport Answers the client's requests.
 * @param baseUrl The API base URL.
 * @return The client.
 */
fun testApi(
    transport: HttpTransport,
    baseUrl: String = TEST_BASE_URL,
): BotgeApi {
    val now = Instant.ofEpochSecond(1_000)
    val store = MemorySecretStore()
    val tokens = OAuthTokens("a1", "r1", now.plusSeconds(3_600).toEpochMilli(), "identify")
    store.write(
        Json.encodeToString(OAuthTokens.serializer(), tokens).toByteArray(),
        AuthSession.TOKEN_KEY,
    )
    val session = AuthSession(DiscordOAuth("123456789012345678"), transport, store) { now }
    return BotgeApi(baseUrl, session, transport)
}
