@testable import BotgeKit
import Foundation
import Testing

/// Parses the 7TV discovery fixture that the Activity, Android and Windows clients parse too.
struct DiscoveryFixtureTests {
  /// One emote as `seventv-page.expected.json` lists it.
  private struct Expected: Decodable, Equatable {
    let id: String
    let name: String
    let image: String
    let preview: String?
    let animated: Bool
    let overlay: Bool
    let tags: [String]
  }

  /// The expected page.
  private struct ExpectedPage: Decodable, Equatable {
    let pageCount: Int
    let emotes: [Expected]
  }

  @Test
  func `the shared discovery fixture parses to the expected emotes`() throws {
    let page = try DiscoveryParser.page(from: SharedFixture.data("discovery/seventv-page.json"))
    let expected = try JSONDecoder().decode(
      ExpectedPage.self,
      from: SharedFixture.data("discovery/seventv-page.expected.json")
    )
    let actual = ExpectedPage(
      pageCount: page.pageCount,
      emotes: page.emotes.map { emote in
        Expected(
          id: emote.sevenTVID ?? "",
          name: emote.name,
          image: emote.image,
          preview: emote.preview,
          animated: emote.isAnimated,
          overlay: emote.isOverlay,
          tags: emote.tags
        )
      }
    )
    #expect(actual == expected)
    #expect(page.emotes.allSatisfy { $0.source == .sevenTV && !$0.isAdded })
  }

  @Test
  func `emote source metadata, tag normalization, and single resolve work`() {
    #expect(EmoteSource.sevenTV.cdnHost == "cdn.7tv.app")
    #expect(EmoteSource.sevenTV.pathPrefix == "7tv")
    #expect(DiscoveryParser.tags([" alpha ", "alpha", ""]) == ["alpha"])
    #expect(DiscoveryParser.tags(fromJSON: "not-json").isEmpty)
    #expect(throws: APIError.malformedResponse) {
      _ = try DiscoveryParser.page(from: Data("{}".utf8))
    }

    let localEmote = CatalogEmote(
      name: "Local",
      source: .sevenTV,
      image: "/a.png",
      isAnimated: false
    )
    let discoveredWithID = CatalogEmote(
      name: "KEKW",
      source: .sevenTV,
      image: "/7tv-cdn/emote/0123456789abcdef01234567/2x.webp",
      isAnimated: true,
      sevenTVID: "0123456789abcdef01234567"
    )
    let catalog = Catalog(emotes: [], canManageEmotes: false, canComposeDiscovery: true)
    #expect(catalog.resolving(localEmote) == localEmote)
    #expect(
      catalog.resolving(discoveredWithID).composeToken == "7tv:0123456789abcdef01234567"
    )
  }
}
