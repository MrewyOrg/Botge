import BotgeKit
import SwiftUI

/// The Mac menu bar commands: sections, search, refresh, copying and switching servers.
struct BotgeCommands: Commands {
  /// The app-wide state the commands change.
  let model: AppModel
  /// The Emotes feature in the front window, while it shows.
  @FocusedValue(EmotesModel.self) private var emotes

  var body: some Commands {
    CommandGroup(before: .sidebar) {
      ForEach(Array(AppSection.sidebar.enumerated()), id: \.element) { index, section in
        Button {
          model.selectedTab = section
        } label: {
          Text(section.title)
        }
        .keyboardShortcut(KeyEquivalent(Character(String(index + 1))))
        .disabled(model.phase != .signedIn)
      }
      Divider()
    }
    CommandGroup(after: .textEditing) {
      Button("Find Emotes") {
        model.selectedTab = .emotes
        model.isSearchFocusRequested = true
      }
      .keyboardShortcut("f")
      .disabled(model.phase != .signedIn)
    }
    CommandMenu("Emotes") {
      Button("Refresh") {
        Task { await emotes?.refresh() }
      }
      .keyboardShortcut("r")
      .disabled(emotes == nil)
      Button("Copy Emote Name") {
        if let emotes, let emote = emotes.commandEmote {
          TextPasteboard.general.copy(emote.name)
        }
      }
      .keyboardShortcut("c", modifiers: [.command, .shift])
      .disabled(emotes?.commandEmote == nil)
      Divider()
      ServerMenu(model: model)
    }
  }
}
