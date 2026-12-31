internal import BotgeClientFFI

/// 7TV emote ID validation, matching the Activity and the bot.
public enum SevenTVID {
  /// Whether `id` is a 24-digit hexadecimal or 26-character alphanumeric 7TV ID.
  ///
  /// - Parameter id: The candidate 7TV emote or set ID.
  /// - Returns: Whether `id` is valid.
  public static func isValid(_ id: String) -> Bool {
    // swiftformat:disable:next acronyms
    isValidSeventvId(id: id)
  }
}
