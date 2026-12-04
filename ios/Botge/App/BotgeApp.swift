import AppIntents
import BotgeKit
import SwiftUI

/// The Botge app: Discord login, then the Emotes, Guess, Server and Settings tabs on iOS, or a
/// sidebar window with a separate Settings window on macOS.
@main
struct BotgeApp: App {
  /// App-wide state shared through the environment and with App Intents.
  @State private var model: AppModel
  /// The appearance chosen in Settings.
  @AppStorage(PreferenceKey.appearance) private var appearance: AppearancePreference = .system

  var body: some Scene {
    WindowGroup {
      RootView()
        .environment(model)
        .preferredColorScheme(appearance.colorScheme)
        #if os(macOS)
        .formStyle(.grouped)
        .frame(minWidth: Metrics.windowMinWidth, minHeight: Metrics.windowMinHeight)
        #endif
    }
    #if os(macOS)
    .defaultSize(width: Metrics.windowWidth, height: Metrics.windowHeight)
    .commands {
      SidebarCommands()
      BotgeCommands(model: model)
    }
    #endif

    #if os(macOS)
    Settings {
      SettingsView()
        .environment(model)
        .preferredColorScheme(appearance.colorScheme)
        .formStyle(.grouped)
        .frame(width: Metrics.settingsWidth, height: Metrics.settingsHeight)
        .appLock()
        .fixtureOverrides()
    }
    #endif
  }

  /// Creates the app model and shares it with App Intents.
  init() {
    let live = AppModel.makeLive()
    _model = State(initialValue: live)
    AppDependencyManager.shared.add(dependency: live.intentDependency)
  }
}
