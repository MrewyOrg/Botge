import BotgeKit
import SwiftUI

/// The Guess feature for the selected server.
struct GuessSection: View {
  /// The selected server's room, owned by the main view.
  let guess: GuessModel?

  var body: some View {
    ServerScope { guild in
      if let guess, guess.guild.id == guild.id {
        GuessView(model: guess)
      }
    }
  }
}
