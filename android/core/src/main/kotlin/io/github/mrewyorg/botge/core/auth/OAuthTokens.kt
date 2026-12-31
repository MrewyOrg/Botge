package io.github.mrewyorg.botge.core.auth

import kotlinx.serialization.Serializable
import uniffi.botge_client_uniffi.isTokenExpiring
import java.time.Duration
import java.time.Instant

/**
 * Discord OAuth2 tokens kept in the [SecretStore].
 *
 * @property accessToken Bearer token sent to Discord and the Botge API.
 * @property refreshToken Token used to renew the access token without another login, when Discord
 *   issued one.
 * @property expiresAtEpochMillis When the access token stops working, in Unix milliseconds.
 * @property scope Granted scopes, space-separated.
 */
@Serializable
public data class OAuthTokens(
    val accessToken: String,
    val refreshToken: String?,
    val expiresAtEpochMillis: Long,
    val scope: String,
) {
    /** When the access token stops working. */
    val expiresAt: Instant
        get() = Instant.ofEpochMilli(expiresAtEpochMillis)

    /** Describes the tokens without their secret values, so logs never carry them. */
    override fun toString(): String = "OAuthTokens(expiresAt=$expiresAt, scope=$scope)"
}

/**
 * Returns whether the access token expires within [margin] of [now].
 *
 * The Activity renews 30 seconds early; the app uses the same default.
 *
 * @param now The current time.
 * @param margin How early to treat the token as expired.
 * @return Whether the token should be renewed before use.
 */
public fun OAuthTokens.isExpiring(
    now: Instant,
    margin: Duration = DEFAULT_RENEWAL_MARGIN,
): Boolean {
    val wholeMillis =
        expiresAtEpochMillis % MILLIS_PER_SECOND == 0L &&
            now.nano == 0 &&
            margin.nano == 0
    return if (wholeMillis) {
        isTokenExpiring(
            expiresAt = expiresAt.epochSecond.coerceAtLeast(0L).toULong(),
            nowSecs = now.epochSecond.coerceAtLeast(0L).toULong(),
            marginSecs = margin.seconds.coerceAtLeast(0L).toULong(),
        )
    } else {
        !expiresAt.isAfter(now.plus(margin))
    }
}

/** Milliseconds in one second. */
private const val MILLIS_PER_SECOND = 1_000L

/** Renew tokens this long before they expire. */
private val DEFAULT_RENEWAL_MARGIN: Duration = Duration.ofSeconds(30)
