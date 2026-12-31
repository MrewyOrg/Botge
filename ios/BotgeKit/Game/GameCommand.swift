/// A message the local player sends to a Guess room.
public enum GameCommand: Equatable, Sendable {
  /// Guesses the current emote's name.
  case guess(String)
  /// Starts a match; ignored while one is running.
  case start

  /// Longest guess the server checks, in UTF-8 bytes.
  public static let maxGuessBytes = 200
}
