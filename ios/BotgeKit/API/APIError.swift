internal import BotgeClientFFI
import Foundation

/// A Botge API request failed, grouped by what the app shows or does next.
public enum APIError: Error, Equatable, Sendable {
  /// Botge is busy or Discord asked it to slow down; retrying shortly can succeed.
  case busy(String)
  /// The server answered with a body the app does not understand.
  case malformedResponse
  /// The request could not reach Botge.
  case network
  /// The server or route does not exist, for example when the app API is disabled.
  case notFound(String)
  /// The user lacks the permission the operation needs.
  case permissionDenied(String)
  /// Botge rejected the request; the message explains why.
  case rejected(String)
  /// Discord no longer accepts the login; the user must log in again.
  case signedOut
  /// Botge or Discord failed; retrying later can succeed.
  case unavailable(String)

  /// HTTP 403.
  static let forbiddenStatus = 403
  /// HTTP 404.
  static let notFoundStatus = 404
  /// HTTP 429.
  static let tooManyRequestsStatus = 429
  /// HTTP 503.
  static let serviceUnavailableStatus = 503

  /// Classifies a non-success answer by status code and the server's message.
  ///
  /// - Parameters:
  ///   - status: The HTTP status code, outside 2xx and 401.
  ///   - message: The explanation Botge sent.
  init(status: Int, message: String) {
    let info = mapHttpError(status: UInt16(clamping: status), body: Data())
    self =
      switch info.kind {
      case .forbidden:
        .permissionDenied(message)

      case .notFound:
        .notFound(message)

      case .rateLimited:
        .busy(message)

      case .unavailable:
        if status == Self.serviceUnavailableStatus {
          .busy(message)
        } else {
          .unavailable(message)
        }

      case .invalidInput, .conflict:
        .rejected(message)

      case .oAuthExpired, .network, .malformed:
        if HTTPStatus.clientError.contains(status) {
          .rejected(message)
        } else {
          .unavailable(message)
        }
      }
  }
}
