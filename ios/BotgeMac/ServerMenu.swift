import BotgeKit
import SwiftUI

/// The menu bar's server switcher, listing the servers the user shares with Botge.
///
/// A menu cannot ask for confirmation, so it is disabled while switching would lose a Guess match
/// or unsaved server edits; the toolbar's switcher asks first instead.
struct ServerMenu: View {
  /// Supplies the loaded servers and what switching would interrupt.
  let model: AppModel
  /// The saved server choice.
  @AppStorage(PreferenceKey.defaultGuildID) private var selectedGuildID = ""

  var body: some View {
    Picker("Server", selection: $selectedGuildID) {
      ForEach(model.guilds) { guild in
        Text(guild.name).tag(guild.id)
      }
    }
    .disabled(model.guilds.isEmpty || model.isPlayingGuess || model.hasUnsavedServerChanges)
  }
}
