@testable import BotgeKit
import Foundation
import Testing

struct CoreBridgeCoverageTests {
  @Test
  func `batch remove, conflict status, and non-UTF-8 bodies are handled`() async throws {
    let invalidUTF8 = StubTransport.Reply.response(status: 200, body: Data([0xFF]))
    let conflict = StubTransport.json(409, ["message": "conflict"])
    let teapot = StubTransport.json(418, ["message": "teapot"])
    let removed = StubTransport.Reply.response(
      status: 200,
      body: Data(#"[{"emoteId":"A","ok":true,"message":"Removed."}]"#.utf8)
    )
    let transport = StubTransport([invalidUTF8, conflict, teapot, removed])
    let api = try TestAPI.signedIn(transport)

    await #expect(throws: APIError.malformedResponse) {
      _ = try await api.guilds()
    }
    await #expect(throws: APIError.rejected("conflict")) {
      _ = try await api.guilds()
    }
    await #expect(throws: APIError.rejected("teapot")) {
      _ = try await api.guilds()
    }
    let changes = try await api.changeEmotes(guild: "1", action: .remove, sevenTVIDs: ["A"])
    #expect(changes.map(\.succeeded) == [true])
  }

  @Test
  func `game phases, discovery trending, and malformed watch frames map through FFI`()
    async throws
  {
    for phase in [GamePhase.lobby, .loading, .ready, .round, .reveal, .final] {
      let state = GameState(phase: phase, round: 1, hint: "ab")
      #expect(state.limitedGuess("abcd") == (phase == .round ? "ab" : "abcd"))
    }
    #expect(GamePhase.loading.isPlaying && GamePhase.ready.isPlaying && !GamePhase.lobby.isPlaying)

    let trendingTransport = StubTransport([
      .response(
        status: 200,
        body: Data(#"{"data":{"emotes":{"search":{"pageCount":1,"items":[]}}}}"#.utf8)
      )
    ])
    let trendingPage = try await SevenTVDiscovery(transport: trendingTransport)
      .page(.trending, number: 1, filter: EmoteFilter())
    #expect(trendingPage.pageCount == 1 && trendingPage.emotes.isEmpty)

    let watchTransport = StubTransport([StubTransport.json(200, ["ticket": "t1"])])
    let badSocket = ScriptedSocket(["not json"])
    let api = try TestAPI.signedIn(watchTransport)
    let watch = CatalogWatch(api: api, connector: ScriptedConnector([badSocket])) { _ in
      throw CancellationError()
    }
    try await watch.run(guild: "1") {
      Issue.record("Malformed watch frame should not trigger onChange")
    }
    #expect(badSocket.isClosed)
  }

  @Test
  func `game loading and ready messages decode over GameConnection`() async throws {
    let transport = StubTransport([StubTransport.json(200, ["ticket": "T1", "userId": "42"])])
    let socket = ScriptedSocket([
      #"{"type":"state","state":{"phase":"loading","round":0,"#
        + #""rounds":5,"roundMs":20000,"players":[]}}"#,
      #"{"type":"state","state":{"phase":"ready","round":1,"#
        + #""rounds":5,"roundMs":20000,"players":[]}}"#
    ])
    let client = try GameClient(
      api: TestAPI.signedIn(transport),
      connector: ScriptedConnector([socket])
    )
    let connection = try await client.join(#require(GameRoomCode("K7QF2M")), guild: "1")
    if case let .state(loading) = try await connection.receive() {
      #expect(loading.phase == .loading)
    } else {
      Issue.record("Expected loading state")
    }
    if case let .state(ready) = try await connection.receive() {
      #expect(ready.phase == .ready)
    } else {
      Issue.record("Expected ready state")
    }
  }

  @Test
  func `malformed API responses throw malformedResponse`() async throws {
    let bad = StubTransport.Reply.response(status: 200, body: Data("{}".utf8))
    let api = try TestAPI.signedIn(StubTransport(Array(repeating: bad, count: 14)))
    await #expect(throws: APIError.malformedResponse) { _ = try await api.catalog(guild: "1") }
    await #expect(throws: APIError.malformedResponse) {
      _ = try await api.addEmote(guild: "1", sevenTVID: "A")
    }
    await #expect(throws: APIError.malformedResponse) {
      _ = try await api.removeEmote(guild: "1", sevenTVID: "A")
    }
    await #expect(throws: APIError.malformedResponse) {
      _ = try await api.changeEmotes(guild: "1", action: .add, sevenTVIDs: ["A"])
    }
    await #expect(throws: APIError.malformedResponse) { _ = try await api.watchTicket(guild: "1") }
    await #expect(throws: APIError.malformedResponse) {
      _ = try await api.catalogHistory(guild: "1")
    }
    await #expect(throws: APIError.malformedResponse) {
      _ = try await api.previewCatalogRestore(revision: 1, guild: "1")
    }
    let preview = CatalogRestorePreview(
      currentRevision: 2,
      targetRevision: 1,
      added: [],
      removed: [],
      updated: [],
      orderChanged: false,
      currentSettings: EmotePolicy(),
      restoredSettings: EmotePolicy()
    )
    await #expect(throws: APIError.malformedResponse) {
      _ = try await api.restoreCatalog(preview, guild: "1")
    }
    await #expect(throws: APIError.malformedResponse) {
      _ = try await api.voiceOptions(guild: "1")
    }
    await #expect(throws: APIError.malformedResponse) {
      _ = try await api.saveVoice(VoiceSettings(), guild: "1")
    }
    await #expect(throws: APIError.malformedResponse) {
      _ = try await api.emotePolicy(guild: "1")
    }
    await #expect(throws: APIError.malformedResponse) {
      _ = try await api.saveEmotePolicy(EmotePolicy(), guild: "1")
    }
    await #expect(throws: APIError.malformedResponse) {
      _ = try await api.borderColor(guild: "1")
    }
    await #expect(throws: APIError.malformedResponse) {
      _ = try await api.saveBorderColor(nil, guild: "1")
    }
  }

  @Test
  func `expired tokens, image paths, and direct filter helpers are covered`() throws {
    let emote = CatalogEmote(
      name: "KEKW",
      source: .sevenTV,
      image: "/7tv-cdn/emote/1/2x.webp",
      isAnimated: true
    )
    #expect(EmoteFilter().matches(emote))
    let expired = OAuthTokens(
      accessToken: "a",
      refreshToken: "r",
      expiresAt: Date(timeIntervalSince1970: 100),
      scope: "identify"
    )
    #expect(expired.isExpiring(at: Date(timeIntervalSince1970: 200)))
    #expect(EmoteImageURL.loadPath(for: "/other/a.png", isAnimated: false) == "/other/a.png")
    #expect(
      EmoteImageURL.loadPath(for: "/7tv-cdn/emote/1/2x.avif?v=1", isAnimated: true)
        == "/7tv-cdn/emote/1/2x.gif?v=1"
    )
    #expect(throws: APIError.malformedResponse) {
      _ = try DiscoveryParser.page(from: Data([0xFF]))
    }
    let response429 = try HTTPURLResponse(
      url: #require(URL(string: "https://discord.com")),
      statusCode: 429,
      httpVersion: nil,
      headerFields: nil
    )
    #expect(throws: LoginFailure.network) {
      _ = try DiscordOAuth.tokens(
        from: Data("{}".utf8),
        response: #require(response429),
        now: Date()
      )
    }
  }

  @Test
  func `non-bearer Discord token and local catalog emote discovery resolution are rejected or kept`(
  )
    throws
  {
    let response200 = try HTTPURLResponse(
      url: #require(URL(string: "https://discord.com")),
      statusCode: 200,
      httpVersion: nil,
      headerFields: nil
    )
    let macToken = Data("""
    {"access_token":"a","refresh_token":"r","expires_in":60,"token_type":"MAC","scope":"identify"}
    """.utf8)
    #expect(throws: LoginFailure.malformedResponse) {
      _ = try DiscordOAuth.tokens(from: macToken, response: #require(response200), now: Date())
    }
    let localEmote = CatalogEmote(
      name: "Local",
      source: .sevenTV,
      image: "/a.png",
      isAnimated: false
    )
    let catalog = Catalog(emotes: [], canManageEmotes: false, canComposeDiscovery: false)
    #expect(catalog.resolving([localEmote]) == [localEmote])
  }

  @Test
  func `catalog history decodes unknown future edit variants`() async throws {
    let body = """
    {"currentRevision":1,"revisions":[
      {"revision":1,"recordedAt":1,"actorId":null,"edit":{"type":"future"}}
    ]}
    """
    let api = try TestAPI.signedIn(StubTransport([.response(status: 200, body: Data(body.utf8))]))
    let history = try await api.catalogHistory(guild: "1")
    #expect(history.revisions.first?.edit.type == "unknown")
  }
}
