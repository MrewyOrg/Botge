/// When the guess field takes focus: as each round starts guessing.
struct GuessFocus: Equatable {
  /// The current round, if any.
  let round: Int?
  /// Whether guesses are accepted.
  let isGuessing: Bool
}
