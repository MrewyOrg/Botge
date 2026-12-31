package io.github.mrewyorg.botge.core.internal

import io.github.mrewyorg.botge.core.game.GameCommand
import io.github.mrewyorg.botge.core.game.GameGuess
import io.github.mrewyorg.botge.core.game.GameMessage
import io.github.mrewyorg.botge.core.game.GamePhase
import io.github.mrewyorg.botge.core.game.GameScore
import io.github.mrewyorg.botge.core.game.GameState
import io.github.mrewyorg.botge.core.game.MatchResult
import uniffi.botge_client_uniffi.GameCommand as FfiGameCommand
import uniffi.botge_client_uniffi.GameMessage as FfiGameMessage
import uniffi.botge_client_uniffi.GamePhase as FfiGamePhase
import uniffi.botge_client_uniffi.GameScore as FfiGameScore
import uniffi.botge_client_uniffi.GameSnapshot as FfiGameSnapshot
import uniffi.botge_client_uniffi.MatchResult as FfiMatchResult
import uniffi.botge_client_uniffi.SharedGuess as FfiSharedGuess

internal fun GamePhase.toFfi(): FfiGamePhase =
    when (this) {
        GamePhase.Final -> FfiGamePhase.FINAL
        GamePhase.Loading -> FfiGamePhase.LOADING
        GamePhase.Lobby -> FfiGamePhase.LOBBY
        GamePhase.Ready -> FfiGamePhase.READY
        GamePhase.Reveal -> FfiGamePhase.REVEAL
        GamePhase.Round -> FfiGamePhase.ROUND
    }

internal fun FfiGamePhase.toCore(): GamePhase =
    when (this) {
        FfiGamePhase.FINAL -> GamePhase.Final
        FfiGamePhase.LOADING -> GamePhase.Loading
        FfiGamePhase.LOBBY -> GamePhase.Lobby
        FfiGamePhase.READY -> GamePhase.Ready
        FfiGamePhase.REVEAL -> GamePhase.Reveal
        FfiGamePhase.ROUND -> GamePhase.Round
    }

internal fun GameState.toFfi(): FfiGameSnapshot =
    FfiGameSnapshot(
        phase = phase.toFfi(),
        round = round.coerceAtLeast(0).toULong(),
        rounds = rounds.coerceAtLeast(0).toULong(),
        roundMs = roundMillis.coerceAtLeast(0).toULong(),
        image = image,
        remainingMs = remainingMillis?.coerceAtLeast(0)?.toULong(),
        hint = hint,
        answer = answer,
        winner = winner,
        points = points?.coerceAtLeast(0)?.toULong(),
        players = players.map { FfiGameScore(it.id, it.score.coerceAtLeast(0).toULong()) },
        guesses = guesses.map { FfiSharedGuess(it.id, it.text) },
        notice = notice,
    )

internal fun FfiGameSnapshot.toCore(): GameState =
    GameState(
        phase = phase.toCore(),
        round = round.toInt(),
        rounds = rounds.toInt(),
        roundMillis = roundMs.toInt(),
        players = players.map { GameScore(it.id, it.score.toInt()) },
        remainingMillis = remainingMs?.toInt(),
        image = image,
        hint = hint,
        answer = answer,
        winner = winner,
        points = points?.toInt(),
        guesses = guesses.map { GameGuess(it.id, it.text) },
        notice = notice,
    )

internal fun FfiGameMessage.toCore(): GameMessage =
    when (this) {
        is FfiGameMessage.State -> GameMessage.State(state.toCore())
        FfiGameMessage.Wrong -> GameMessage.Wrong
        is FfiGameMessage.Error -> GameMessage.Error(message)
    }

internal fun GameMessage.toFfi(): FfiGameMessage =
    when (this) {
        is GameMessage.State -> FfiGameMessage.State(state.toFfi())
        GameMessage.Wrong -> FfiGameMessage.Wrong
        is GameMessage.Error -> FfiGameMessage.Error(message)
    }

internal fun GameCommand.toFfi(): FfiGameCommand =
    when (this) {
        GameCommand.Start -> FfiGameCommand.Start
        is GameCommand.Guess -> FfiGameCommand.Guess(text)
    }

internal fun FfiMatchResult.toCore(): MatchResult =
    when (this) {
        FfiMatchResult.NobodyScored -> MatchResult.NobodyScored
        FfiMatchResult.Tie -> MatchResult.Tie
        is FfiMatchResult.Won -> MatchResult.Won(playerId)
    }
