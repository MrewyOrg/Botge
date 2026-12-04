import BotgeKit
import SwiftUI

/// The Emotes feature for the selected server, hidden while a Guess match runs.
struct EmotesSection: View {
  /// Provides the API and whether a match runs.
  @Environment(AppModel.self) private var model

  var body: some View {
    ServerScope { guild in
      EmotesView(guild: guild, app: model)
        .id(guild.id)
    }
    .overlay {
      if model.isPlayingGuess {
        GuessLockView()
      }
    }
  }
}
