import BotgeKit
import SwiftUI

/// The main window after login on macOS: a sidebar of Botge features beside the selected one.
struct MainSplitView: View {
  /// Narrowest the sidebar gets.
  private static let sidebarMinWidth: CGFloat = 160
  /// The sidebar's usual width.
  private static let sidebarIdealWidth: CGFloat = 190

  /// Provides the API and the selected section.
  @Environment(AppModel.self) private var model
  /// The selected server's Guess room, kept here so a match survives switching sections.
  @State private var guess: GuessModel?

  var body: some View {
    NavigationSplitView {
      List(AppSection.sidebar, id: \.self, selection: selection) { section in
        Label(section.title, systemImage: section.systemImage)
          .accessibilityIdentifier("sidebar.\(section.rawValue)")
      }
      .navigationSplitViewColumnWidth(min: Self.sidebarMinWidth, ideal: Self.sidebarIdealWidth)
    } detail: {
      switch model.selectedTab {
      case .emotes:
        EmotesSection()

      case .guess:
        GuessSection(guess: guess)

      case .server:
        ServerSection()

      case .settings:
        SettingsView()
      }
    }
    .hostsGuess($guess)
  }

  /// The sidebar selection; the sidebar always keeps one section selected.
  private var selection: Binding<AppSection?> {
    Binding {
      model.selectedTab
    } set: { section in
      if let section {
        model.selectedTab = section
      }
    }
  }
}
