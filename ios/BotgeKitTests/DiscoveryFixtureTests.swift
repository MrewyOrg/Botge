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
}
