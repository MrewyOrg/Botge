@testable import BotgeKit
import BotgeClientFFI
import Foundation
import Testing

struct ValidationParityTests {
  private struct SevenTVIDCase: Decodable {
    let id: String
    let valid: Bool
  }

  private struct SevenTVURLCase: Decodable {
    let url: String
    let expectedId: String?
  }

  private struct SnowflakeCase: Decodable {
    let raw: String
    let valid: Bool
    let trimmed: String?
  }

  private struct StrictURLCase: Decodable {
    let raw: String
    let expected: String?
  }

  private struct ExtensionExpectedURL: Decodable {
    let baseUrl: String
    let originPattern: String
  }

  private struct ExtensionURLCase: Decodable {
    let raw: String
    let expected: ExtensionExpectedURL?
  }

  private struct ServerURLs: Decodable {
    let strict: [StrictURLCase]
    let `extension`: [ExtensionURLCase]
  }

  private struct BorderHexCase: Decodable {
    let raw: String
    let expected: String?
    let cssHex: String?
  }

  private struct BearerTokenCase: Decodable {
    let raw: String
    let valid: Bool
  }

  private struct ComposeTokenCase: Decodable {
    let token: String
    let valid: Bool
  }

  private struct GameImageTokenCase: Decodable {
    let token: String
    let valid: Bool
  }

  private struct CdnURLCase: Decodable {
    let path: String
    let animated: Bool
    let expected: String?
  }

  private struct CdnURLs: Decodable {
    let preserveExtension: [CdnURLCase]
    let forceGifOrPng: [CdnURLCase]
  }

  private struct RoomCodeParseCase: Decodable {
    let raw: String
    let code: String?
    let instanceId: String?
  }

  private struct RoomCodeBytesCase: Decodable {
    let bytes: [UInt8]
    let code: String
    let instanceId: String
  }

  private struct RoomCodes: Decodable {
    let parse: [RoomCodeParseCase]
    let fromBytes: [RoomCodeBytesCase]
  }

  private struct GuessLimitCase: Decodable {
    let phase: String
    let hint: String?
    let typed: String
    let expected: String
    let formattedHint: String
  }

  private struct Vectors: Decodable {
    let sevenTvIds: [SevenTVIDCase]
    let sevenTvUrls: [SevenTVURLCase]
    let snowflakes: [SnowflakeCase]
    let serverUrls: ServerURLs
    let borderHexes: [BorderHexCase]
    let bearerTokens: [BearerTokenCase]
    let composeTokens: [ComposeTokenCase]
    let gameImageTokens: [GameImageTokenCase]
    let cdnUrls: CdnURLs
    let roomCodes: RoomCodes
    let guessLimits: [GuessLimitCase]
  }

  private static func loadVectors() throws -> Vectors {
    try JSONDecoder().decode(
      Vectors.self,
      from: SharedFixture.data("parity/validation-vectors.json")
    )
  }

  @Test
  func `identifier and URL validation vectors match BotgeKit and BotgeClientFFI`() throws {
    let vectors = try Self.loadVectors()
    for item in vectors.sevenTvIds {
      #expect(SevenTVID.isValid(item.id) == item.valid)
      // swiftformat:disable:next acronyms
      #expect(isValidSeventvId(id: item.id) == item.valid)
    }
    for item in vectors.sevenTvUrls {
      // swiftformat:disable:next acronyms
      #expect(parseSeventvEmoteUrl(raw: item.url) == item.expectedId)
    }
    for item in vectors.snowflakes {
      #expect((try? validateSnowflake(raw: item.raw, label: "id")) == item.trimmed)
      if item.valid, item.raw == item.trimmed {
        #expect(AppConfiguration.isSnowflake(item.raw))
      }
    }
    for item in vectors.serverUrls.strict {
      // swiftformat:disable:next acronyms
      let normalized = try? normalizeApiBaseUrl(raw: item.raw, policy: .strict)
      #expect(normalized?.baseUrl == item.expected)
    }
    for item in vectors.serverUrls.extension {
      // swiftformat:disable:next acronyms
      let normalized = try? normalizeApiBaseUrl(raw: item.raw, policy: .extensionUserInput)
      #expect(normalized?.baseUrl == item.expected?.baseUrl)
      #expect(normalized?.originPattern == item.expected?.originPattern)
    }
  }

  @Test
  func `token, border, and CDN vectors match BotgeKit and BotgeClientFFI`() throws {
    let vectors = try Self.loadVectors()
    for item in vectors.borderHexes {
      #expect((try? normalizeBorderHex(raw: item.raw)) == item.expected)
      #expect(borderCssHex(serverHex: item.raw) == item.cssHex)
      let expectedBorder = item.expected.flatMap { $0.isEmpty ? nil : $0 }
      #expect(BorderColor(hex: item.raw)?.hex == expectedBorder)
    }
    for item in vectors.bearerTokens {
      #expect(isValidBearerToken(raw: item.raw) == item.valid)
    }
    for item in vectors.composeTokens {
      #expect(Composition.isComposeToken(item.token) == item.valid)
    }
    let gameClient = try GameClient(
      api: TestAPI.signedIn(StubTransport([])),
      connector: ScriptedConnector([])
    )
    for item in vectors.gameImageTokens {
      #expect((gameClient.imageURL(for: item.token) != nil) == item.valid)
    }
    for item in vectors.cdnUrls.preserveExtension {
      #expect(EmoteImageURL.url(for: item.path)?.absoluteString == item.expected)
    }
    for item in vectors.cdnUrls.forceGifOrPng {
      // swiftformat:disable:next acronyms
      let resolved = resolveCdnImageUrl(
        path: item.path,
        policy: .forceGifOrPng,
        animated: item.animated
      )
      #expect(resolved == item.expected)
      if item.expected != nil {
        let loadPath = EmoteImageURL.loadPath(for: item.path, isAnimated: item.animated)
        #expect(EmoteImageURL.requestURL(for: loadPath)?.absoluteString == item.expected)
      }
    }
  }

  @Test
  func `room code and guess limit vectors match BotgeKit and BotgeClientFFI`() throws {
    let vectors = try Self.loadVectors()
    for item in vectors.roomCodes.parse {
      let parsed = GameRoomCode(item.raw)
      #expect(parsed?.code == item.code)
      #expect(parsed?.instanceID == item.instanceId)
    }
    for item in vectors.roomCodes.fromBytes {
      let generated = try roomCodeFromRandomBytes(bytes: Data(item.bytes))
      #expect(generated.code == item.code)
      #expect(generated.instanceId == item.instanceId)
    }
    for item in vectors.guessLimits {
      let phase: BotgeKit.GamePhase = item.phase == "round" ? .round : .reveal
      let state = GameState(phase: phase, round: 1, hint: item.hint)
      #expect(state.limitedGuess(item.typed) == item.expected)
      #expect(formatHintSlots(hint: item.hint) == item.formattedHint)
    }
  }
}
