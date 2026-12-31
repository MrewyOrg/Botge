@testable import BotgeKit
import BotgeClientFFI
import Foundation
import Testing

struct DiscoveryCacheParityTests {
  private struct CacheTrace: Decodable {
    let name: String
    let steps: [DiscoveryCacheParityStep]
  }

  private struct Traces: Decodable {
    let discoveryCacheTraces: [CacheTrace]
  }

  @Test
  func `discovery cache traces match parity vectors`() throws {
    let traces = try JSONDecoder().decode(
      Traces.self,
      from: SharedFixture.data("parity/catalog-sync-traces.json")
    )
    for trace in traces.discoveryCacheTraces {
      let cache = DiscoveryCacheHandle(ttlSecs: 120, maxEntries: 32)
      for step in trace.steps {
        try applyCacheStep(step, on: cache, traceName: trace.name)
      }
    }
  }

  private func applyCacheStep(
    _ step: DiscoveryCacheParityStep,
    on cache: DiscoveryCacheHandle,
    traceName: String
  )
    throws
  {
    let mode: BotgeClientFFI.DiscoveryMode = step.mode == "top" ? .top : .trending
    let filter = makeFilter(query: step.query ?? "")
    switch step.operation {
    case "beginRequest":
      #expect(cache.beginRequest() == step.expectedTicket, "\(traceName)")

    case "applyPage":
      let page = try makePage(ids: step.ids, pageCount: #require(step.pageCount))
      let applied = try cache.applyPage(
        ticket: #require(step.ticket),
        mode: mode,
        filter: filter,
        pageNum: #require(step.page),
        page: page,
        nowSecs: #require(step.nowSecs)
      )
      #expect((applied != nil) == step.expectedApplied, "\(traceName)")
      if step.hasExpectedIDs {
        #expect(applied?.map(\.id) == step.expectedIDs, "\(traceName)")
      }

    case "tryCached":
      let cached = try cache.tryApplyCached(
        mode: mode,
        filter: filter,
        nowSecs: #require(step.nowSecs)
      )
      #expect((cached != nil) == step.expectedHit, "\(traceName)")
      if step.hasExpectedIDs {
        #expect(cached?.map(\.id) == step.expectedIDs, "\(traceName)")
      }

    default:
      Issue.record("Unexpected discovery cache op: \(step.operation)")
    }
  }

  private func makeFilter(query: String) -> BotgeClientFFI.EmoteFilter {
    BotgeClientFFI.EmoteFilter(
      query: query,
      tagsInput: "",
      motion: .any,
      overlay: .any,
      addedOnly: false,
      includeSyntheticTags: true,
      maxTagTerms: 12
    )
  }

  private func makePage(ids: [String], pageCount: UInt32) -> BotgeClientFFI.DiscoveryPage {
    let emotes = ids.map { identifier in
      DiscoveryEmote(
        id: identifier,
        name: identifier,
        image: "/7tv-cdn/emote/\(identifier)/2x.webp",
        preview: nil,
        animated: false,
        overlay: false,
        tags: []
      )
    }
    return BotgeClientFFI.DiscoveryPage(pageCount: pageCount, emotes: emotes)
  }
}
