import BotgeKit

extension EmotesModel {
  /// The emote the menu bar's Copy Emote Name acts on: the previewed one, else the only
  /// selected one.
  var commandEmote: CatalogEmote? {
    if case let .preview(emote) = sheet {
      return emote
    }
    guard selection.count == 1, let id = selection.first else {
      return nil
    }

    return visibleEmotes.first { $0.id == id }
  }
}
