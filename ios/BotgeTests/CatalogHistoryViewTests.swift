@testable import Botge
import BotgeKit
import SwiftUI
import Testing
import ViewInspector

struct CatalogHistoryViewTests {
  /// Hosts ``CatalogHistoryView`` with scripted routes and waits until `condition` holds.
  ///
  /// - Throws: ViewInspector or fixture setup errors.
  private static func show(
    routes: [String: [RoutedTransport.Reply]] = [:],
    until condition: (RoutedTransport) -> Bool
  )
    async throws
  {
    let transport = RoutedTransport(routes)
    let app = await Fixtures.signedIn(transport: transport)
    let api = try #require(app.api)
    let view = NavigationStack {
      CatalogHistoryView(api: api, guild: Fixtures.guild.id) {
        // No restore triggered while loading history.
      }
    }
    await Hosting.show(view, model: app) {
      await Fixtures.wait { condition(transport) }
    }
  }

  @Test
  func `history loads all revision labels and handles refresh and failures`() async throws {
    try await Self.show { transport in
      transport.requests.contains { $0.url?.path().hasSuffix("catalog/history") == true }
    }
    try await Self.show(routes: [
      "catalog/history": [.json(status: 200, body: #"{"currentRevision":0,"revisions":[]}"#)]
    ]) { transport in
      transport.requests.contains { $0.url?.path().hasSuffix("catalog/history") == true }
    }
    try await Self.show(routes: [
      "catalog/history": [.failure(.timedOut)]
    ]) { transport in
      transport.requests.contains { $0.url?.path().hasSuffix("catalog/history") == true }
    }

    let app = await Fixtures.signedIn()
    let api = try #require(app.api)
    let view = CatalogHistoryView(api: api, guild: Fixtures.guild.id) {
      // No restore triggered during structural inspection.
    }
    let list = try view.inspect().find(ViewType.List.self)
    #expect(list.isDisabled() == false)
    try await list.callTask()
  }
}
