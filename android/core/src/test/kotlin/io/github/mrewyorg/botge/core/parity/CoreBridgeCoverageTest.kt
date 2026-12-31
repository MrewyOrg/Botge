package io.github.mrewyorg.botge.core.parity

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.game.GameCommand
import io.github.mrewyorg.botge.core.game.GameMessage
import io.github.mrewyorg.botge.core.game.GamePhase
import io.github.mrewyorg.botge.core.game.GameScore
import io.github.mrewyorg.botge.core.game.GameState
import io.github.mrewyorg.botge.core.game.GuessEffect
import io.github.mrewyorg.botge.core.game.GuessSession
import io.github.mrewyorg.botge.core.game.toCore
import io.github.mrewyorg.botge.core.internal.decodeAddEmoteWithDefaults
import io.github.mrewyorg.botge.core.internal.decodeCatalogWithDefaults
import io.github.mrewyorg.botge.core.internal.decodeGuildsWithDefaults
import io.github.mrewyorg.botge.core.internal.decodeHistoryWithDefaults
import io.github.mrewyorg.botge.core.internal.decodeRemoveEmoteWithDefaults
import io.github.mrewyorg.botge.core.internal.mapApiErrorInfo
import io.github.mrewyorg.botge.core.internal.toCore
import io.github.mrewyorg.botge.core.internal.toCoreApiError
import io.github.mrewyorg.botge.core.internal.toFfi
import io.github.mrewyorg.botge.core.sync.CatalogSyncSession
import io.github.mrewyorg.botge.core.sync.WatchEventInput
import io.github.mrewyorg.botge.core.sync.WatchStatus
import uniffi.botge_client_uniffi.ApiErrorInfo
import uniffi.botge_client_uniffi.ApiErrorKind
import uniffi.botge_client_uniffi.BotgeCoreException
import uniffi.botge_client_uniffi.OAuthCallbackErrorKind
import uniffi.botge_client_uniffi.TokenErrorKind
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue
import uniffi.botge_client_uniffi.CatalogEdit as FfiCatalogEdit
import uniffi.botge_client_uniffi.GameCommand as FfiGameCommand
import uniffi.botge_client_uniffi.GuessEffect as FfiGuessEffect

class CoreBridgeCoverageTest {
    @Test
    fun mapsAllErrorKindsAndExceptions() {
        assertEquals(
            ApiError.SignedOut,
            mapApiErrorInfo(401, ApiErrorInfo(ApiErrorKind.O_AUTH_EXPIRED, "exp")),
        )
        assertEquals(
            ApiError.Network,
            mapApiErrorInfo(0, ApiErrorInfo(ApiErrorKind.NETWORK, "net")),
        )
        assertEquals(
            ApiError.MalformedResponse,
            mapApiErrorInfo(500, ApiErrorInfo(ApiErrorKind.MALFORMED, "bad")),
        )
        assertEquals(
            ApiError.Rejected("conflict"),
            mapApiErrorInfo(409, ApiErrorInfo(ApiErrorKind.CONFLICT, "conflict")),
        )
        assertEquals(
            ApiError.Rejected("invalid"),
            mapApiErrorInfo(400, ApiErrorInfo(ApiErrorKind.INVALID_INPUT, "invalid")),
        )
        assertEquals(
            ApiError.Busy("busy"),
            mapApiErrorInfo(503, ApiErrorInfo(ApiErrorKind.UNAVAILABLE, "busy")),
        )
        assertEquals(
            ApiError.Unavailable("down"),
            mapApiErrorInfo(502, ApiErrorInfo(ApiErrorKind.UNAVAILABLE, "down")),
        )
        assertEquals(
            ApiError.NotFound("missing"),
            BotgeCoreException.Api(ApiErrorKind.NOT_FOUND, "missing").toCoreApiError(),
        )
        assertEquals(
            ApiError.MalformedResponse,
            BotgeCoreException.Malformed("bad").toCoreApiError(),
        )
        assertEquals(
            ApiError.Rejected("bad"),
            BotgeCoreException.Validation("bad").toCoreApiError(),
        )
        assertEquals(
            ApiError.SignedOut,
            BotgeCoreException.Token(TokenErrorKind.REJECTED, "tok").toCoreApiError(),
        )
        assertEquals(
            ApiError.Rejected("cb"),
            BotgeCoreException.OAuthCallback(OAuthCallbackErrorKind.DENIED, "cb").toCoreApiError(),
        )
    }

    @Test
    fun guessSessionAndEffectsCoverAllVariants() {
        GuessSession().use { session ->
            assertEquals(GuessEffect.Connect("r1"), session.beginJoin("r1").single())
            session.joined("r1", "u1")
            assertEquals("u1", session.state.userId)
            val effects =
                session.onMessage(session.state.generation, GameMessage.Error("boom"))
            assertEquals(listOf(GuessEffect.CloseSocket), effects)
            assertEquals("boom", session.state.notice)
        }
        assertEquals(
            GuessEffect.SendCommand(null, "t1"),
            FfiGuessEffect.SendCommand(FfiGameCommand.Join("t1")).toCore(),
        )
        assertEquals(
            GuessEffect.SendCommand(GameCommand.Start),
            FfiGuessEffect.SendCommand(FfiGameCommand.Start).toCore(),
        )
        assertEquals(
            GuessEffect.SendCommand(GameCommand.Guess("g")),
            FfiGuessEffect.SendCommand(FfiGameCommand.Guess("g")).toCore(),
        )
        assertEquals(
            GuessEffect.ScheduleReconnect(1_000L),
            FfiGuessEffect.ScheduleReconnect(1_000uL).toCore(),
        )
        val state =
            GameState(
                phase = GamePhase.Reveal,
                round = 1,
                rounds = 3,
                roundMillis = 20_000,
                players = listOf(GameScore("42", 3)),
                answer = "KEKW",
                winner = "42",
                points = 3,
            )
        assertEquals(state.answer, state.toFfi().toCore().answer)
        assertEquals(GameMessage.Error("err"), GameMessage.Error("err").toFfi().toCore())
        assertEquals(null, GameState(GamePhase.Lobby).let { it.toFfi().toCore().notice })
    }

    @Test
    fun watchStopAndLegacyWireDefaultsCoverRemainingPaths() {
        CatalogSyncSession().use { sync ->
            val transition = sync.stepWatch(WatchEventInput.Stop)
            assertEquals(WatchStatus.Stopped, transition.status)
            assertTrue(transition.effects.isEmpty())
        }
        assertEquals("m", decodeAddEmoteWithDefaults("""{"message":"m"}""").message)
        assertEquals("m", decodeRemoveEmoteWithDefaults("""{"message":"m"}""").message)
        assertEquals(1, decodeGuildsWithDefaults("""{"guilds":[{"id":"1","name":"A"}]}""").size)
        assertTrue(decodeCatalogWithDefaults("""{"emotes":[]}""").emotes.isEmpty())
        assertEquals(
            1L,
            decodeHistoryWithDefaults(
                """{"currentRevision":1,"revisions":[{"revision":1,"recordedAt":1,""" +
                    """"edit":{"type":"removed","name":"X"}}]}""",
            ).currentRevision,
        )
        assertEquals(
            "unknown",
            decodeHistoryWithDefaults(
                """{"currentRevision":1,"revisions":[{"revision":1,"recordedAt":1,""" +
                    """"edit":{"type":"future"}}]}""",
            ).revisions.single().edit.type,
        )
        assertEquals(FfiCatalogEdit.Unknown, FfiCatalogEdit.Unknown)
        assertFailsWith<BotgeCoreException.Malformed> { decodeGuildsWithDefaults("bad") }
        assertFailsWith<BotgeCoreException.Malformed> { decodeCatalogWithDefaults("{}") }
        assertFailsWith<BotgeCoreException.Malformed> { decodeAddEmoteWithDefaults("{}") }
        assertFailsWith<BotgeCoreException.Malformed> { decodeRemoveEmoteWithDefaults("{}") }
        assertFailsWith<BotgeCoreException.Malformed> { decodeHistoryWithDefaults("{}") }
        assertNull(
            decodeHistoryWithDefaults("""{"currentRevision":1,"revisions":[]}""")
                .revisions
                .firstOrNull(),
        )
    }
}
