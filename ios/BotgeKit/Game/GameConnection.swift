internal import BotgeClientFFI
import Foundation

/// An open connection to a Guess room.
///
/// Receive in one task and send from another; closing ends both.
public struct GameConnection: Sendable {
  /// The signed-in user's Discord account ID, as it appears in the scoreboard.
  public let userID: String
  /// The room connection.
  private let socket: any MessageSocket

  /// Wraps an accepted connection.
  ///
  /// - Parameters:
  ///   - userID: The signed-in user's Discord account ID.
  ///   - socket: The room connection, after the join message was sent.
  init(userID: String, socket: any MessageSocket) {
    self.userID = userID
    self.socket = socket
  }

  /// Sends a command to the room.
  ///
  /// - Parameter command: The command; guesses longer than the server checks are not sent.
  /// - Throws: ``APIError/network`` when the connection is closed.
  public func send(_ command: GameCommand) async throws(APIError) {
    let ffiCommand: BotgeClientFFI.GameCommand
    switch command {
    case .start:
      ffiCommand = .start

    case let .guess(text):
      if text.utf8.count > GameCommand.maxGuessBytes {
        return
      }
      ffiCommand = .guess(text: text)
    }

    guard let text = try? encodeGameCommand(cmd: ffiCommand) else {
      throw .malformedResponse
    }

    do {
      try await socket.send(text)
    } catch {
      throw .network
    }
  }

  /// Waits for the next message the app understands, skipping unknown ones.
  ///
  /// - Returns: The message.
  /// - Throws: ``APIError/network`` when the connection ends.
  public func receive() async throws(APIError) -> GameMessage {
    while true {
      let text: String
      do {
        text = try await socket.receive()
      } catch {
        throw .network
      }
      if let message = try? parseGameMessage(raw: text) {
        return CoreBridge.gameMessage(from: message)
      }
    }
  }

  /// Closes the connection, which frees the player's place in the room.
  public func close() {
    socket.close()
  }
}
