import BotgeKit
import SwiftUI

/// The main menu after login on iOS: one tab per Botge feature.
struct MainTabView: View {
  /// The tabs, also used by App Intents to open a specific one.
  typealias Section = AppSection

  /// Provides the API for the feature tabs.
  @Environment(AppModel.self) private var model
  /// The selected server's Guess room, kept here so a match survives switching tabs.
  @State private var guess: GuessModel?

  var body: some View {
    @Bindable var model = model
    TabView(selection: $model.selectedTab) {
      Tab("Emotes", systemImage: "face.smiling", value: .emotes) {
        EmotesSection()
      }
      Tab("Guess", systemImage: "gamecontroller", value: .guess) {
        GuessSection(guess: guess)
      }
      Tab("Server", systemImage: "server.rack", value: .server) {
        ServerSection()
      }
      Tab("Settings", systemImage: "gearshape", value: .settings) {
        SettingsView()
      }
    }
    .tabBarMinimizeBehavior(.onScrollDown)
    .hostsGuess($guess)
  }
}
