@testable import Botge
import BotgeKit
import Testing

struct EmoteGridPagingTests {
  @Test
  func `a page that fits on screen keeps loading the next one`() async {
    let app = await Fixtures.signedIn()
    let model = EmotesModel(guild: Fixtures.guild, app: app)
    model.source = .discovery(.top)
    await model.syncDiscovery()
    // Only a few results, so the end of the grid is on screen at once.
    let few = Array(model.visibleEmotes.prefix(3))
    model.discoveries[.top]?.emotes = few
    model.discoveries[.top]?.isLoading = true
    let grid = EmoteGrid(model: model, emotes: model.visibleEmotes, source: model.source)
    await Hosting.show(grid, model: app) {
      // The end appeared while a page was loading; finishing that load loads the next page.
      model.discoveries[.top]?.isLoading = false
      await Fixtures.wait { model.discovery.page >= 2 }
    }
    #expect(model.discovery.page >= 2)
  }
}
