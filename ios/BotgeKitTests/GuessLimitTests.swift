import BotgeKit
import Testing

struct GuessLimitTests {
  @Test
  func `guesses stop at the hint's length while a round is open`() {
    let round = GameState(phase: .round, round: 1, hint: "c_t_A_")
    #expect(round.limitedGuess("catJAMS") == "catJAM")
    #expect(round.limitedGuess("catJAM") == "catJAM")
    #expect(round.limitedGuess("cat") == "cat")
    #expect(round.limitedGuess("").isEmpty)
  }

  @Test
  func `guesses are left alone outside a round or without a hint`() {
    #expect(GameState(phase: .round, round: 1).limitedGuess("catJAMS") == "catJAMS")
    #expect(GameState(phase: .reveal, round: 1, hint: "c_t").limitedGuess("catJAM") == "catJAM")
    #expect(GameState(phase: .lobby).limitedGuess("catJAM") == "catJAM")
  }

  @Test
  func `the limit counts characters, not bytes`() {
    let round = GameState(phase: .round, round: 1, hint: "é_")
    #expect(round.limitedGuess("éèê") == "éè")
  }
}
