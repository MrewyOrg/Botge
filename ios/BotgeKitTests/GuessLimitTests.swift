import BotgeKit
import Foundation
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
  func `the limit counts Unicode scalars, not bytes`() {
    let round = GameState(phase: .round, round: 1, hint: "é_")
    #expect(round.limitedGuess("éèê") == "éè")
  }

  @Test
  func `guesses are limited like the shared fixture`() throws {
    struct Case: Decodable {
      let about: String
      let phase: String
      let hint: String
      let text: String
      let expected: String
    }
    struct Fixture: Decodable {
      let cases: [Case]
    }

    let fixture = try JSONDecoder().decode(
      Fixture.self,
      from: SharedFixture.data("game/guess-limit.json")
    )
    #expect(!fixture.cases.isEmpty)
    for item in fixture.cases {
      let state = GameState(
        phase: item.phase == "round" ? .round : .reveal,
        round: 1,
        hint: item.hint
      )
      #expect(state.limitedGuess(item.text) == item.expected, "\(item.about)")
    }
  }
}
