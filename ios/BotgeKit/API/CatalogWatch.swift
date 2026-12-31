internal import BotgeClientFFI
import Foundation

/// Keeps a catalog watch connection open and reports when the server's catalog may have changed.
///
/// Each connection presents a fresh one-use ticket. When a connection fails or the server ends
/// it (at the latest after an hour), the watch reconnects after a delay that doubles from one
/// second up to thirty, and resets once a connection is accepted. Messages carry no catalog
/// data; the caller reloads the catalog.
public struct CatalogWatch: Sendable {
  /// Waits for a duration and throws when the task is cancelled.
  public typealias Pause = @Sendable (Duration) async throws -> Void

  /// The first reconnect delay.
  public static let initialDelay: Duration = .milliseconds(Int64(watchDelayMs(attempt: 0)))
  /// The longest reconnect delay.
  public static let maximumDelay: Duration = .seconds(maximumDelaySeconds)
  /// The longest reconnect delay in seconds.
  static let maximumDelaySeconds = 30

  /// Issues tickets.
  private let api: BotgeAPI
  /// Opens connections.
  private let connector: any SocketConnecting
  /// Waits between attempts; tests skip the wait.
  private let pause: Pause

  /// Creates a watch.
  ///
  /// - Parameters:
  ///   - api: The client that issues watch tickets.
  ///   - connector: Opens WebSocket connections.
  ///   - pause: Waits between attempts; throws when the task is cancelled.
  public init(
    api: BotgeAPI,
    connector: any SocketConnecting,
    pause: @escaping Pause = Self.sleep
  ) {
    self.api = api
    self.connector = connector
    self.pause = pause
  }

  /// Sleeps for `duration` on the task clock.
  ///
  /// - Parameter duration: How long to wait.
  /// - Throws: `CancellationError` when the task is cancelled.
  public static func sleep(_ duration: Duration) async throws {
    try await Task.sleep(for: duration)
  }

  /// Watches `guild` until the task is cancelled or the login is rejected.
  ///
  /// - Parameters:
  ///   - guild: The Discord server ID.
  ///   - onChange: Called after each change notice.
  /// - Throws: ``APIError/signedOut`` when the login is rejected; returns normally when
  ///   cancelled.
  public func run(guild: String, onChange: @escaping @Sendable () async -> Void)
    async throws(APIError)
  {
    let reducer = WatchReducerHandle()
    var transition = reducer.step(input: .start)
    while !Task.isCancelled {
      if case .stopped = transition.status {
        return
      }
      do {
        let ticket = try await api.watchTicket(guild: guild)
        _ = reducer.step(input: .ticketIssued(ticket: ticket))
        transition = try await runSocket(
          ticket: ticket,
          reducer: reducer,
          onChange: onChange
        )
      } catch .signedOut {
        _ = reducer.step(input: .ticketRejectedAuth)
        throw .signedOut
      } catch {
        transition = reducer.step(input: .ticketTransientError)
      }

      guard case let .disconnected(_, delayMs) = transition.status,
            await (try? pause(.milliseconds(Int64(delayMs)))) != nil
      else {
        return
      }

      transition = reducer.step(input: .retryTimerFired)
    }
  }

  /// Opens one WebSocket connection, drives `reducer` across watch frames, and returns the
  /// terminal transition when the socket closes or errors.
  ///
  /// - Parameters:
  ///   - ticket: One-use watch ticket.
  ///   - reducer: The watch state machine.
  ///   - onChange: Called when the server signals a change or reconnect catch-up.
  /// - Returns: The transition that ended this connection.
  /// - Throws: ``APIError/malformedResponse`` when the watch WebSocket URL is invalid.
  private func runSocket(
    ticket: String,
    reducer: WatchReducerHandle,
    onChange: @Sendable () async -> Void
  )
    async throws(APIError) -> WatchTransition
  {
    guard let url = await api.socketURL("catalog/ws"),
          let command = try? encodeWatchCommand(cmd: .watch(ticket: ticket))
    else {
      throw .malformedResponse
    }

    let socket = connector.connect(to: url)
    defer { socket.close() }
    return await withTaskCancellationHandler {
      _ = reducer.step(input: .socketOpen)
      do {
        try await socket.send(command)
        while !Task.isCancelled {
          let text = try await socket.receive()
          guard let event = try? parseWatchEvent(raw: text) else {
            return reducer.step(input: .malformedFrame)
          }

          let transition = reducer.step(input: .frame(watchEvent: event))
          if transition.effects.contains(.refreshCatalog) {
            await onChange()
          }
          if case .disconnected = transition.status {
            return transition
          }
        }
      } catch {
        // The connection ended; fall through to socketClosed.
      }
      return reducer.step(input: .socketClosed)
    } onCancel: {
      socket.close()
    }
  }
}
