package io.github.mrewyorg.botge.core.parity

import io.github.mrewyorg.botge.core.auth.OAuthTokens
import io.github.mrewyorg.botge.core.internal.CoreParityBridge
import io.github.mrewyorg.botge.core.internal.OAuthSessionBridge
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.jsonObject
import uniffi.botge_client_uniffi.ApiErrorKind
import uniffi.botge_client_uniffi.BotgeCoreException
import uniffi.botge_client_uniffi.EnsureTokenOutcome
import uniffi.botge_client_uniffi.OAuthCallbackErrorKind
import uniffi.botge_client_uniffi.TokenErrorKind
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class OAuthParityTest {
    private val traces = ParityFixtures.loadObject("parity/oauth-traces.json")

    @Test
    fun tokenResponsesMatchParityTraces() {
        for (item in traces.arr("tokenResponses")) {
            val entry = item.jsonObject
            val expected = entry.obj("expected")
            if (expected.str("kind") == "ok") {
                val tokens =
                    CoreParityBridge.parseTokenResponse(
                        entry.int("status"),
                        entry.str("body"),
                        entry.long("nowSecs"),
                    )
                assertEquals(expected.str("accessToken"), tokens.accessToken)
                assertEquals(expected.optStr("refreshToken"), tokens.refreshToken)
                assertEquals(expected.long("expiresAt"), tokens.expiresAt.toLong())
                assertEquals(expected.str("scope"), tokens.scope)
            } else {
                val err =
                    assertFailsWith<BotgeCoreException.Token> {
                        CoreParityBridge.parseTokenResponse(
                            entry.int("status"),
                            entry.str("body"),
                            entry.long("nowSecs"),
                        )
                    }
                val kind =
                    when (expected.str("error")) {
                        "rejected" -> TokenErrorKind.REJECTED
                        "rate_limited" -> TokenErrorKind.RATE_LIMITED
                        "unavailable" -> TokenErrorKind.UNAVAILABLE
                        "malformed" -> TokenErrorKind.MALFORMED
                        else -> error("unexpected token error")
                    }
                assertEquals(kind, err.kind)
            }
        }
    }

    @Test
    fun activityTokensMatchParityTraces() {
        for (item in traces.arr("activityTokens")) {
            val entry = item.jsonObject
            val expected = entry.obj("expected")
            if (expected.str("kind") == "ok") {
                val tok =
                    CoreParityBridge.parseActivityToken(
                        entry.int("status"),
                        entry.str("body"),
                        entry.long("nowMs"),
                    )
                assertEquals(expected.str("value"), tok.value)
                assertEquals(expected.long("expiresAtMs"), tok.expiresAtMs.toLong())
            } else {
                val err =
                    assertFailsWith<BotgeCoreException.Api> {
                        CoreParityBridge.parseActivityToken(
                            entry.int("status"),
                            entry.str("body"),
                            entry.long("nowMs"),
                        )
                    }
                val kind =
                    when (expected.str("errorKind")) {
                        "oauth_expired" -> ApiErrorKind.O_AUTH_EXPIRED
                        "malformed" -> ApiErrorKind.MALFORMED
                        else -> error("unexpected activity error")
                    }
                assertEquals(kind, err.kind)
            }
        }
    }

    @Test
    fun callbacksMatchParityTraces() {
        for (item in traces.arr("callbacks")) {
            val entry = item.jsonObject
            val expected = entry.obj("expected")
            if (expected.str("kind") == "ok") {
                val code =
                    CoreParityBridge.validateCallback(
                        entry.str("redirectUrl"),
                        entry.str("expectedState"),
                    )
                assertEquals(expected.str("code"), code)
            } else {
                val err =
                    assertFailsWith<BotgeCoreException.OAuthCallback> {
                        CoreParityBridge.validateCallback(
                            entry.str("redirectUrl"),
                            entry.str("expectedState"),
                        )
                    }
                val kind =
                    when (expected.str("error")) {
                        "state_mismatch" -> OAuthCallbackErrorKind.STATE_MISMATCH
                        "denied" -> OAuthCallbackErrorKind.DENIED
                        "missing_code" -> OAuthCallbackErrorKind.MISSING_CODE
                        "invalid_url" -> OAuthCallbackErrorKind.INVALID_URL
                        else -> error("unexpected callback error")
                    }
                assertEquals(kind, err.kind)
            }
        }
    }

    @Test
    fun sessionTracesMatchParityTraces() {
        for (trace in traces.arr("sessionTraces")) {
            OAuthSessionBridge().use { session ->
                for (step in trace.jsonObject.arr("steps")) {
                    runStep(session, step.jsonObject)
                }
            }
        }
    }

    private fun runStep(
        session: OAuthSessionBridge,
        step: JsonObject,
    ) {
        when (step.str("op")) {
            "signIn" -> {
                session.signIn(
                    OAuthTokens(
                        accessToken = step.str("accessToken"),
                        refreshToken = step.optStr("refreshToken"),
                        expiresAtEpochMillis = step.long("expiresAt") * 1_000L,
                        scope = "identify",
                    ),
                )
                assertEquals(step.bool("expectedSignedIn"), session.isSignedIn)
            }

            "signOut" -> {
                assertEquals(step.optStr("expectedRevokedToken"), session.signOut())
                assertEquals(step.bool("expectedSignedIn"), session.isSignedIn)
            }

            "ensureValidToken" -> {
                assertOutcome(session.ensureValidToken(step.long("nowSecs")), step)
            }

            "forceRefresh" -> {
                assertOutcome(session.forceRefresh(), step)
            }

            "completeRefresh" -> {
                val applied =
                    session.completeRefresh(
                        step.long("epoch"),
                        OAuthTokens(
                            accessToken = step.str("accessToken"),
                            refreshToken = step.optStr("refreshToken"),
                            expiresAtEpochMillis = step.long("expiresAt") * 1_000L,
                            scope = "identify",
                        ),
                    )
                assertEquals(step.bool("expectedApplied"), applied)
            }

            "shouldRetryOAuthExpired" -> {
                assertEquals(step.bool("expectedRetry"), session.shouldRetryOAuthExpired())
            }

            else -> {
                error("unexpected op ${step.str("op")}")
            }
        }
    }

    private fun assertOutcome(
        outcome: EnsureTokenOutcome,
        step: JsonObject,
    ) {
        when (step.str("expectedAction")) {
            "ready" -> {
                val ready = assertIs<EnsureTokenOutcome.Ready>(outcome)
                assertEquals(step.str("expectedToken"), ready.accessToken)
            }

            "start_refresh" -> {
                val start = assertIs<EnsureTokenOutcome.StartRefresh>(outcome)
                assertEquals(step.long("expectedEpoch"), start.epoch.toLong())
            }

            "await_in_flight_refresh" -> {
                val wait = assertIs<EnsureTokenOutcome.AwaitInFlightRefresh>(outcome)
                assertEquals(step.long("expectedEpoch"), wait.epoch.toLong())
                assertEquals(step.long("expectedWaiters"), wait.waiters.toLong())
            }

            "needs_sign_in" -> {
                assertIs<EnsureTokenOutcome.NeedsSignIn>(outcome)
            }

            else -> {
                error("unexpected action ${step.str("expectedAction")}")
            }
        }
    }
}
