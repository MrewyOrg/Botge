internal import BotgeClientFFI
import Foundation

extension CoreBridge {
  /// Maps an FFI `DiscoveryEmote` record to `BotgeKit`'s ``CatalogEmote``.
  ///
  /// - Parameter emote: The FFI discovery emote.
  /// - Returns: The mapped catalog emote.
  static func catalogEmote(fromDiscovery emote: BotgeClientFFI.DiscoveryEmote) -> CatalogEmote {
    catalogEmote(from: discoveryEmoteToCatalog(emote: emote))
  }

  /// Maps a `BotgeKit` ``CatalogEmote`` with a 7TV ID to an FFI `DiscoveryEmote`.
  ///
  /// - Parameter emote: A catalog emote with `sevenTVID`.
  /// - Returns: The FFI discovery emote, or `nil` when `sevenTVID` is absent.
  static func ffiDiscoveryEmote(from emote: CatalogEmote) -> BotgeClientFFI.DiscoveryEmote? {
    guard let id = emote.sevenTVID else {
      return nil
    }

    return BotgeClientFFI.DiscoveryEmote(
      id: id,
      name: emote.name,
      image: emote.image,
      preview: emote.preview,
      animated: emote.isAnimated,
      overlay: emote.isOverlay,
      tags: emote.tags
    )
  }

  /// Maps an FFI `GamePhase` enum to `BotgeKit`'s ``GamePhase``.
  ///
  /// - Parameter phase: The FFI game phase.
  /// - Returns: The mapped game phase.
  static func gamePhase(from phase: BotgeClientFFI.GamePhase) -> GamePhase {
    switch phase {
    case .lobby:
      .lobby

    case .loading:
      .loading

    case .ready:
      .ready

    case .round:
      .round

    case .reveal:
      .reveal

    case .final:
      .final
    }
  }

  /// Maps `BotgeKit`'s ``GamePhase`` to FFI `GamePhase`.
  ///
  /// - Parameter phase: The Swift game phase.
  /// - Returns: The FFI game phase.
  static func ffiGamePhase(from phase: GamePhase) -> BotgeClientFFI.GamePhase {
    switch phase {
    case .lobby:
      .lobby

    case .loading:
      .loading

    case .ready:
      .ready

    case .round:
      .round

    case .reveal:
      .reveal

    case .final:
      .final
    }
  }

  /// Maps an FFI `GameSnapshot` record to `BotgeKit`'s ``GameState``.
  ///
  /// - Parameter snapshot: The FFI game snapshot.
  /// - Returns: The mapped game state.
  static func gameState(from snapshot: BotgeClientFFI.GameSnapshot) -> GameState {
    GameState(
      phase: gamePhase(from: snapshot.phase),
      round: Int(snapshot.round),
      rounds: Int(snapshot.rounds),
      roundMilliseconds: Int(snapshot.roundMs),
      players: snapshot.players.map { GameScore(id: $0.id, score: Int($0.score)) },
      remainingMilliseconds: snapshot.remainingMs.map { Int($0) },
      image: snapshot.image,
      hint: snapshot.hint,
      answer: snapshot.answer,
      winner: snapshot.winner,
      points: snapshot.points.map { Int($0) },
      guesses: snapshot.guesses.map { GameGuess(id: $0.id, text: $0.text) },
      notice: snapshot.notice
    )
  }

  /// Maps `BotgeKit`'s ``GameState`` to an FFI `GameSnapshot` record.
  ///
  /// - Parameter state: The Swift game state.
  /// - Returns: The FFI game snapshot.
  static func ffiGameSnapshot(from state: GameState) -> BotgeClientFFI.GameSnapshot {
    let players = state.players.map { player in
      BotgeClientFFI.GameScore(id: player.id, score: UInt64(max(0, player.score)))
    }
    let guesses = state.guesses.map { guess in
      BotgeClientFFI.SharedGuess(id: guess.id, text: guess.text)
    }
    return BotgeClientFFI.GameSnapshot(
      phase: ffiGamePhase(from: state.phase),
      round: UInt64(max(0, state.round)),
      rounds: UInt64(max(0, state.rounds)),
      roundMs: UInt64(max(0, state.roundMilliseconds)),
      image: state.image,
      remainingMs: state.remainingMilliseconds.map { UInt64(max(0, $0)) },
      hint: state.hint,
      answer: state.answer,
      winner: state.winner,
      points: state.points.map { UInt64(max(0, $0)) },
      players: players,
      guesses: guesses,
      notice: state.notice
    )
  }

  /// Maps an FFI `GameMessage` enum to `BotgeKit`'s ``GameMessage``.
  ///
  /// - Parameter message: The FFI game message.
  /// - Returns: The mapped game message.
  static func gameMessage(from message: BotgeClientFFI.GameMessage) -> GameMessage {
    switch message {
    case let .state(snapshot):
      .state(gameState(from: snapshot))

    case .wrong:
      .wrong

    case let .error(reason):
      .error(reason)
    }
  }

  /// Maps an FFI `MatchResult` enum to `BotgeKit`'s ``MatchResult``.
  ///
  /// - Parameter result: The FFI match result.
  /// - Returns: The mapped match result.
  static func matchResult(from result: BotgeClientFFI.MatchResult) -> MatchResult {
    switch result {
    case .nobodyScored:
      .nobodyScored

    case .tie:
      .tie

    case let .won(playerID):
      .won(player: playerID)
    }
  }

  /// Maps `BotgeKit`'s ``EmoteFilter`` to an FFI `EmoteFilter` record.
  ///
  /// - Parameter filter: The Swift emote filter.
  /// - Returns: The FFI emote filter.
  static func ffiFilter(_ filter: EmoteFilter) -> BotgeClientFFI.EmoteFilter {
    let motion: BotgeClientFFI.MotionFilter =
      switch filter.motion {
      case .any:
        .any

      case .animated:
        .animated

      case .still:
        .static
      }
    let overlay: BotgeClientFFI.OverlayFilter =
      switch filter.overlay {
      case .any:
        .any

      case .overlaying:
        .overlaying

      case .regular:
        .regular
      }
    return BotgeClientFFI.EmoteFilter(
      query: filter.query,
      tagsInput: filter.tagTerms.joined(separator: ","),
      motion: motion,
      overlay: overlay,
      addedOnly: filter.showsOnlyAdded,
      includeSyntheticTags: true,
      maxTagTerms: UInt32(EmoteFilter.maxTagTerms)
    )
  }

  /// Maps `BotgeKit`'s ``DiscoveryMode`` to FFI `DiscoveryMode`.
  ///
  /// - Parameter mode: The Swift discovery mode.
  /// - Returns: The FFI discovery mode.
  static func ffiDiscoveryMode(_ mode: DiscoveryMode) -> BotgeClientFFI.DiscoveryMode {
    switch mode {
    case .trending:
      .trending

    case .top:
      .top
    }
  }

  /// Maps an FFI `DiscoveryPage` record to `BotgeKit`'s ``DiscoveryPage``.
  ///
  /// - Parameter page: The FFI discovery page.
  /// - Returns: The mapped discovery page.
  static func discoveryPage(from page: BotgeClientFFI.DiscoveryPage) -> DiscoveryPage {
    DiscoveryPage(
      emotes: page.emotes.map(catalogEmote(fromDiscovery:)),
      pageCount: Int(page.pageCount)
    )
  }
}
