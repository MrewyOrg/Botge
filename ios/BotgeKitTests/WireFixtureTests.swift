@testable import BotgeKit
import Foundation
import Testing

struct WireFixtureTests {
  private static let kekw = "0123456789abcdef01234567"
  private static let wide = "abcdefghijklmnopqrstuvwxyz"

  private static func state(_ name: String) throws -> GameState {
    let message = try decode(GameMessage.self, from: name)
    guard case let .state(room) = message else {
      Issue.record("Expected a state message in \(name)")
      throw DecodingError.dataCorrupted(.init(codingPath: [], debugDescription: name))
    }

    return room
  }

  private static func decode<Value: Decodable>(_: Value.Type, from name: String) throws -> Value {
    try JSONDecoder().decode(Value.self, from: data(name))
  }

  private static func data(_ name: String) throws -> Data {
    let root = URL(fileURLWithPath: #filePath)
      .deletingLastPathComponent()
      .deletingLastPathComponent()
      .deletingLastPathComponent()
    let url = root
      .appendingPathComponent("tests")
      .appendingPathComponent("fixtures")
      .appendingPathComponent("wire")
      .appendingPathComponent("\(name).json")
    return try Data(contentsOf: url)
  }

  @Test
  func `catalog page matches the server catalog`() throws {
    let catalog = try Self.decode(Catalog.self, from: "catalog-page")
    #expect(catalog.canManageEmotes && !catalog.canComposeDiscovery)
    let first = try #require(catalog.emotes.first)
    #expect(first.name == "KEKW" && first.source == .sevenTV && first.isAdded)
    #expect(first.isAnimated && !first.isOverlay && first.composeToken == "KEKW")
    #expect(first.sevenTVID == Self.kekw && first.tags == ["laugh", "frog"])
    #expect(first.preview == "/7tv-cdn/emote/\(Self.kekw)/4x.webp")
    let last = try #require(catalog.emotes.last)
    #expect(last.name == "wide pepe" && !last.isAdded && last.isOverlay)
    #expect(last.composeToken == nil && last.preview == nil && last.sevenTVID == Self.wide)
  }

  @Test
  func `settings match their response types`() throws {
    let voice = try Self.decode(VoiceOptions.self, from: "voice-settings")
    #expect(voice.settings.channelID == "123456789012345678")
    #expect(!voice.settings.isStatusEnabled && voice.settings.status == "🌴")
    #expect(voice.channels.map(\.name) == ["General", "Stage"])
    let policy = try Self.decode(EmotePolicyOptions.self, from: "emote-settings")
    #expect(policy.policy.sevenTVSet == Self.kekw && !policy.policy.allowsEveryone)
    #expect(policy.policy.allowedRoleIDs == ["323456789012345678"])
    #expect(policy.roles.map(\.name) == ["Emote Manager", "Moderator"])
    let border = try Self.decode(BorderResponse.self, from: "border-color")
    #expect(border.color == "FF7700")
    #expect(try Self.decode(BorderResponse.self, from: "border-cleared").color.isEmpty)
  }

  @Test
  func `game messages match the room connection`() throws {
    let lobby = try Self.state("game-lobby")
    #expect(lobby.phase == .lobby && lobby.roundMilliseconds == 20_000)
    #expect(lobby.notice?.contains("at least 10") == true)
    let round = try Self.state("game-round")
    #expect(round.phase == .round && round.hint == "K__W")
    #expect(round.remainingMilliseconds == 5_000)
    #expect(round.guesses.map(\.text) == ["cat"] && round.round == 2)
    let reveal = try Self.state("game-reveal")
    #expect(reveal.phase == .reveal && reveal.answer == "KEKW")
    #expect(reveal.winner == "42" && reveal.points == 3)
    #expect(try Self.decode(GameMessage.self, from: "game-wrong") == .wrong)
    let failure = try Self.decode(GameMessage.self, from: "game-error")
    #expect(failure == .error("Could not join the game. Reopen it to try again."))
    let ticket = try Self.decode(GameTicket.self, from: "game-ticket")
    #expect(ticket.ticket == "golden-game-ticket" && ticket.userID == "42")
  }

  @Test
  func `watch tickets decode the connection kind`() throws {
    let ticket = try Self.decode(WatchTicket.self, from: "watch-ticket")
    #expect(ticket.ticket == "golden-watch-ticket")
    #expect(try Self.decode(WatchMessage.self, from: "watch-watching").type == "watching")
    #expect(try Self.decode(WatchMessage.self, from: "watch-changed").type == "changed")
    #expect(try Self.decode(WatchMessage.self, from: "watch-error").type == "error")
  }

  @Test
  func `history guilds and changes match their types`() throws {
    let history = try Self.decode(CatalogHistory.self, from: "catalog-history")
    #expect(history.currentRevision == 4)
    let newest = try #require(history.revisions.first)
    #expect(newest.edit.type == "restored" && newest.edit.revision == 1 && newest.actorID == "42")
    let added = try #require(history.revisions.dropFirst(3).first)
    #expect(added.edit.type == "added" && added.edit.name == "KEKW")
    let baseline = try #require(history.revisions.last)
    #expect(baseline.edit.type == "baseline" && baseline.actorID == nil)
    let preview = try Self.decode(CatalogRestorePreview.self, from: "catalog-preview")
    #expect(preview.added == ["Wave"] && preview.removed == ["KEKW"])
    #expect(preview.updated == ["peepo"] && preview.orderChanged)
    #expect(preview.restoredSettings.sevenTVSet == nil)
    #expect(preview.restoredSettings.allowsEveryone)
    let restored = try Self.decode(BotgeAPI.CatalogRestoreResult.self, from: "catalog-restored")
    #expect(restored.currentRevision == 5)
    let guilds = try Self.decode(SharedGuildList.self, from: "guilds")
    #expect(guilds.guilds.first?.isAdministrator == true)
    #expect(guilds.guilds.first?.icon?.host == "cdn.discordapp.com")
    #expect(guilds.guilds.last?.icon == nil && guilds.guilds.last?.isAdministrator == false)
    let changes = try Self.decode([EmoteChange].self, from: "emote-changes")
    #expect(changes.first?.succeeded == true && changes.first?.emoteID == Self.kekw)
    #expect(changes.last?.succeeded == false)
    #expect(changes.last?.message == "That name is already used.")
  }
}
