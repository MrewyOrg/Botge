@testable import BotgeKit
import BotgeClientFFI
import Foundation
import Testing

struct WatchParityTests {
  private struct WatchTrace: Decodable {
    let name: String
    let steps: [WatchParityStep]
  }

  private struct Traces: Decodable {
    let watchTraces: [WatchTrace]
  }

  private static let staticInputs: [String: WatchEventInput] = [
    "start": .start,
    "socketOpen": .socketOpen,
    "frameWatching": .frame(watchEvent: .watching),
    "frameChanged": .frame(watchEvent: .changed),
    "malformedFrame": .malformedFrame,
    "socketClosed": .socketClosed,
    "ticketTransientError": .ticketTransientError,
    "ticketRejectedAuth": .ticketRejectedAuth,
    "retryTimerFired": .retryTimerFired
  ]

  @Test
  func `watch reducer traces match parity vectors`() throws {
    let traces = try JSONDecoder().decode(
      Traces.self,
      from: SharedFixture.data("parity/catalog-sync-traces.json")
    )
    for trace in traces.watchTraces {
      let handle = WatchReducerHandle()
      for step in trace.steps {
        let transition = try handle.step(input: watchInput(for: step))
        assertWatchStatus(
          transition.status,
          expectedPhase: step.expectedPhase,
          expectedDelayMs: step.expectedDelayMs,
          traceName: trace.name
        )
        #expect(
          transition.effects.map(mapEffect) == step.expectedEffects,
          "\(trace.name): \(step.operation)"
        )
      }
    }
  }

  private func watchInput(for step: WatchParityStep) throws -> WatchEventInput {
    if let staticInput = Self.staticInputs[step.operation] {
      return staticInput
    }
    if step.operation == "ticketIssued" {
      return try .ticketIssued(ticket: #require(step.ticket))
    }
    if step.operation == "frameError" {
      return try .frame(watchEvent: .error(message: #require(step.message)))
    }
    return try #require(nil, "Unknown watch op \(step.operation)")
  }

  private func assertWatchStatus(
    _ status: WatchStatus,
    expectedPhase: String,
    expectedDelayMs: UInt64?,
    traceName: String
  ) {
    switch status {
    case .idle:
      #expect(expectedPhase == "idle", "\(traceName)")

    case .connecting:
      #expect(expectedPhase == "connecting", "\(traceName)")

    case .live:
      #expect(expectedPhase == "live", "\(traceName)")

    case let .disconnected(_, delayMs):
      #expect(expectedPhase == "disconnected", "\(traceName)")
      #expect(delayMs == expectedDelayMs, "\(traceName)")

    case .stopped:
      #expect(expectedPhase == "stopped", "\(traceName)")
    }
  }

  private func mapEffect(_ effect: WatchEffect) -> WatchParityEffect {
    switch effect {
    case .fetchTicket:
      .fetchTicket

    case .openSocket:
      .openSocket

    case let .sendWatch(ticket):
      .sendWatch(ticket)

    case .closeSocket:
      .closeSocket

    case .refreshCatalog:
      .refreshCatalog

    case let .scheduleRetry(delayMs):
      .scheduleRetry(delayMs)
    }
  }
}
