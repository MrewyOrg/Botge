import Foundation

enum WatchParityEffect: Decodable, Equatable {
  case closeSocket
  case fetchTicket
  case openSocket
  case refreshCatalog
  case scheduleRetry(UInt64)
  case sendWatch(String)

  init(from decoder: any Decoder) throws {
    let container = try decoder.singleValueContainer()
    if let text = try? container.decode(String.self) {
      self = try Self.fromLabel(text, container: container)
      return
    }

    let map = try container.decode([String: WatchParityEffectValue].self)
    if case let .string(ticket)? = map["send_watch"] {
      self = .sendWatch(ticket)
    } else if case let .int(delay)? = map["schedule_retry"] {
      self = .scheduleRetry(UInt64(delay))
    } else {
      throw DecodingError.dataCorruptedError(
        in: container,
        debugDescription: "Invalid watch effect object"
      )
    }
  }

  private static func fromLabel(_ text: String, container: any SingleValueDecodingContainer)
    throws -> Self
  {
    switch text {
    case "fetch_ticket":
      .fetchTicket

    case "open_socket":
      .openSocket

    case "close_socket":
      .closeSocket

    case "refresh_catalog":
      .refreshCatalog

    default:
      throw DecodingError.dataCorruptedError(
        in: container,
        debugDescription: "Unknown watch effect: \(text)"
      )
    }
  }
}
