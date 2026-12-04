import BotgeKit
import SwiftUI

/// Keeps the selected server's Guess room alive above the feature views, so a match survives
/// switching tabs or sidebar sections.
private struct GuessHost: ViewModifier {
  /// Provides the servers and the API.
  @Environment(AppModel.self) private var model
  /// The saved server choice.
  @AppStorage(PreferenceKey.defaultGuildID) private var selectedGuildID = ""
  /// Whether the app is in the foreground.
  @Environment(\.scenePhase) private var scenePhase
  /// The selected server's Guess room.
  @Binding var guess: GuessModel?

  func body(content: Content) -> some View {
    content
      .onChange(of: model.guilds.first { $0.id == selectedGuildID }?.id, initial: true) {
        guess = model.guilds
          .first { $0.id == selectedGuildID }
          .map { GuessModel(guild: $0, app: model) }
      }
      #if os(iOS)
      .task {
        await GuessActivityController.endLeftovers()
      }
      #endif
      .onChange(of: scenePhase) { _, phase in
        if phase == .active {
          guess?.resume()
        }
      }
      .task(id: guess?.taskID) {
        await guess?.play()
      }
  }
}

extension View {
  /// Creates, plays and resumes the selected server's Guess room in `guess`.
  ///
  /// - Parameter guess: Where the room is kept for the Guess feature view.
  /// - Returns: The view hosting the room.
  func hostsGuess(_ guess: Binding<GuessModel?>) -> some View {
    modifier(GuessHost(guess: guess))
  }
}
