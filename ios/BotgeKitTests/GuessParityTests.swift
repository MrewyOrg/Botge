@testable import BotgeKit
import BotgeClientFFI
import Foundation
import Testing

struct GuessParityTests {
  private struct SessionTrace: Decodable {
    let name: String
    let maxAutoReconnect: UInt32
    let steps: [GuessParityStep]
  }

  private struct Traces: Decodable {
    let snapshotChecks: [GuessSnapshotCheck]
    let sessionTraces: [SessionTrace]
  }

  private static func loadTraces() throws -> Traces {
    try JSONDecoder().decode(
      Traces.self,
      from: SharedFixture.data("parity/guess-traces.json")
    )
  }

  @Test
  func `guess snapshot checks match BotgeKit and BotgeClientFFI`() throws {
    for check in try Self.loadTraces().snapshotChecks {
      let payload = GuessParityMessage(type: "state", state: check.snapshot, message: nil)
      let json = try JSONEncoder().encode(payload)
      let message = try JSONDecoder().decode(BotgeKit.GameMessage.self, from: json)
      if case let .state(state) = message {
        #expect(state.phase.isPlaying == check.expectedIsPlaying)
        #expect(state.rank(of: check.userID) == check.expectedRank)
        #expect(
          GameState.blur(remaining: check.blurRemainingSecs, length: check.blurLengthSecs)
            == check.expectedBlur
        )
        let expectedResult: BotgeKit.MatchResult =
          switch check.expectedMatchResult.kind {
          case "tie":
            .tie

          case "won":
            try .won(player: #require(check.expectedMatchResult.playerID))

          default:
            .nobodyScored
          }
        #expect(state.result == expectedResult)
      } else {
        Issue.record("Expected state message")
      }
    }
  }

  @Test
  func `guess state-machine traces match parity vectors`() throws {
    for trace in try Self.loadTraces().sessionTraces {
      let handle = GuessStateHandle(maxAutoReconnect: trace.maxAutoReconnect)
      for step in trace.steps {
        try applyStep(step, on: handle, traceName: trace.name)
      }
    }
  }

  private func applyStep(
    _ step: GuessParityStep,
    on handle: GuessStateHandle,
    traceName: String
  )
    throws
  {
    switch step.operation {
    case "beginJoin":
      _ = try handle.beginJoin(room: #require(step.room))
      #expect(handle.generation() == step.expectedGeneration, "\(traceName)")
      #expect(handle.connected() == step.expectedConnected, "\(traceName)")

    case "joined":
      // swiftformat:disable:next acronyms
      try handle.joined(room: #require(step.room), userId: step.userId)
      #expect(handle.generation() == step.expectedGeneration, "\(traceName)")
      #expect(handle.connected() == step.expectedConnected, "\(traceName)")

    case "onMessage":
      try applyMessageStep(step, on: handle, traceName: traceName)

    case "setDraft":
      try handle.setDraft(text: #require(step.text))
      #expect(handle.draft() == step.expectedDraft, "\(traceName)")

    case "prepareSubmit":
      #expect(handle.prepareSubmit() == step.expectedSubmitted, "\(traceName)")
      #expect(handle.draft() == step.expectedDraft, "\(traceName)")
      #expect(handle.wasWrong() == step.expectedWasWrong, "\(traceName)")

    case "joinFailed":
      let delay = try handle.joinFailed(msg: #require(step.messageText ?? step.reason))
      #expect(handle.generation() == step.expectedGeneration, "\(traceName)")
      #expect(delay == step.expectedRetryDelayMs, "\(traceName)")
      #expect(handle.notice() == step.expectedNotice, "\(traceName)")

    case "onDisconnect":
      let delay = try handle.onDisconnect(
        generation: #require(step.generation),
        reason: #require(step.reason)
      )
      #expect(delay == step.expectedRetryDelayMs, "\(traceName)")
      #expect(handle.generation() == step.expectedGeneration, "\(traceName)")
      if let expectedNotice = step.expectedNotice {
        #expect(handle.notice() == expectedNotice, "\(traceName)")
      }

    case "leave":
      _ = handle.leave()
      #expect(handle.generation() == step.expectedGeneration, "\(traceName)")
      #expect(handle.connected() == step.expectedConnected, "\(traceName)")
      #expect(handle.room() == step.expectedRoom, "\(traceName)")

    default:
      Issue.record("Unexpected guess op: \(step.operation)")
    }
  }

  private func applyMessageStep(
    _ step: GuessParityStep,
    on handle: GuessStateHandle,
    traceName: String
  )
    throws
  {
    let payload = try #require(step.messagePayload)
    let raw = try String(bytes: JSONEncoder().encode(payload), encoding: .utf8)
    let decoded = try parseGameMessage(raw: #require(raw))
    _ = try handle.onMessage(generation: #require(step.generation), msg: decoded)
    assertOptionalBool(
      step.hasExpectedWasWrong,
      handle.wasWrong(),
      step.expectedWasWrong,
      traceName
    )
    assertOptionalBool(
      step.hasExpectedIsPlaying,
      handle.isPlaying(),
      step.expectedIsPlaying,
      traceName
    )
    assertOptionalBool(
      step.hasExpectedLeaveConfirmation,
      handle.needsLeaveConfirmation(),
      step.expectedNeedsLeaveConfirmation,
      traceName
    )
    if let expectedGeneration = step.expectedGeneration {
      #expect(handle.generation() == expectedGeneration, "\(traceName)")
    }
    assertOptionalBool(
      step.hasExpectedConnected,
      handle.connected(),
      step.expectedConnected,
      traceName
    )
    if payload.type == "error", step.expectedNotice == nil {
      #expect(handle.notice() == nil, "\(traceName)")
    }
  }

  private func assertOptionalBool(
    _ shouldCheck: Bool,
    _ actual: Bool,
    _ expected: Bool,
    _ traceName: String
  ) {
    if shouldCheck {
      #expect(actual == expected, "\(traceName)")
    }
  }
}
