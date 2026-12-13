@testable import Botge
import BotgeKit
import Foundation
import SwiftUI
import Testing

/// Draws the Mac window's screens with fixtures; snapshots land in
/// ``MacHosting/snapshotDirectory``.
@Suite(.serialized)
struct MacWindowTests {
  /// Temporarily selects the fixture server in shared defaults for one snapshot check.
  private static func withDefaultGuild(_ body: () async -> Void) async {
    let key = PreferenceKey.defaultGuildID
    let prior = UserDefaults.standard.object(forKey: key)
    UserDefaults.standard.set(Fixtures.guild.id, forKey: key)
    defer { UserDefaults.standard.set(prior, forKey: key) }
    await body()
  }

  @Test
  func `the sidebar lists the server features and leaves Settings to its window`() {
    #expect(AppSection.sidebar == [.emotes, .guess, .server])
    #expect(AppSection.sidebar.map(\.systemImage) == [
      "face.smiling",
      "gamecontroller",
      "server.rack"
    ])
    #expect(AppSection.settings.systemImage == "gearshape")
  }

  @Test(arguments: [AppSection.emotes, .guess, .server, .settings])
  func `every section draws in the main window`(section: AppSection) async {
    await Self.withDefaultGuild {
      let model = await Fixtures.signedIn()
      model.selectedTab = section
      let png = await MacHosting.snapshot(MainSplitView(), model: model, name: "main-\(section)")
      #expect(png != nil)
    }
  }

  @Test
  func `the Emotes section draws dark and at the narrowest size`() async {
    await Self.withDefaultGuild {
      let model = await Fixtures.signedIn()
      #expect(await MacHosting.snapshot(
        MainSplitView(),
        model: model,
        name: "main-emotes-dark",
        appearance: .darkAqua
      ) != nil)
      #expect(await MacHosting.snapshot(
        MainSplitView(),
        model: model,
        name: "main-emotes-narrow",
        size: CGSize(width: Metrics.windowMinWidth, height: Metrics.windowMinHeight)
      ) != nil)
    }
  }

  @Test
  func `login, settings, composer and preview draw`() async {
    await Self.withDefaultGuild {
      let signedOut = Fixtures.model(signedIn: false)
      await signedOut.restore()
      #expect(await MacHosting.snapshot(RootView(), model: signedOut, name: "login") != nil)
      let model = await Fixtures.signedIn()
      let settingsSize = CGSize(width: Metrics.settingsWidth, height: Metrics.settingsHeight)
      #expect(await MacHosting.snapshot(
        SettingsView(),
        model: model,
        name: "settings",
        size: settingsSize
      ) != nil)
      let emotes = EmotesModel(guild: Fixtures.guild, app: model)
      _ = emotes.compose(Fixtures.added)
      #expect(await MacHosting.snapshot(
        ComposerView(composition: .constant(emotes.composition)),
        model: model,
        name: "composer",
        size: settingsSize
      ) != nil)
      #expect(await MacHosting.snapshot(
        EmotePreviewView(opened: Fixtures.added, model: emotes),
        model: model,
        name: "preview",
        size: settingsSize
      ) != nil)
    }
  }

  @Test
  func `the Copy Emote Name command acts on the previewed emote, else a single selection`() async {
    let model = await Fixtures.signedIn()
    let emotes = EmotesModel(guild: Fixtures.guild, app: model)
    await emotes.load()
    #expect(emotes.commandEmote == nil)
    emotes.sheet = .preview(Fixtures.discovered)
    #expect(emotes.commandEmote == Fixtures.discovered)
    emotes.sheet = .composer
    let visible = emotes.visibleEmotes
    #expect(visible.count >= 2)
    emotes.selection = Set(visible.prefix(1).map(\.id))
    #expect(emotes.commandEmote == visible.first)
    emotes.selection = Set(visible.prefix(2).map(\.id))
    #expect(emotes.commandEmote == nil)
  }

  @Test
  func `the Find command asks the Emotes search field for focus once`() async {
    await Self.withDefaultGuild {
      let model = await Fixtures.signedIn()
      model.selectedTab = .server
      model.isSearchFocusRequested = true
      model.selectedTab = .emotes
      await MacHosting.snapshot(MainSplitView(), model: model, name: "find")
      #expect(!model.isSearchFocusRequested)
    }
  }

  @Test
  func `a discovery page that fits the window keeps loading the next one`() async {
    let model = await Fixtures.signedIn()
    let emotes = EmotesModel(guild: Fixtures.guild, app: model)
    emotes.source = .discovery(.trending)
    await emotes.syncDiscovery()
    let few = Array(emotes.visibleEmotes.prefix(3))
    emotes.discoveries[.trending]?.emotes = few
    emotes.discoveries[.trending]?.isLoading = true
    let grid = EmoteGrid(model: emotes, emotes: emotes.visibleEmotes, source: emotes.source)
    await MacHosting.snapshot(grid, model: model, name: "discovery-end") {
      // The end appeared while a page was loading; finishing that load loads the next page.
      emotes.discoveries[.trending]?.isLoading = false
      await Fixtures.wait { emotes.discovery.page >= 2 }
    }
    #expect(emotes.discovery.page >= 2)
  }
}
