public import Foundation

/// Calls the Botge app API (`/app/v1`) with the signed-in user's Discord token.
///
/// Every request is a JSON `POST`, like the Activity's. When Botge reports an expired token
/// (`oauth_expired`), the client renews it once and retries, mirroring the Activity.
public actor BotgeAPI {
  /// The code Botge sends when it rejected the bearer token.
  static let expiredCode = "oauth_expired"
  /// HTTP 401.
  static let unauthorizedStatus = 401

  /// The app API base URL, such as `https://botge.example.com/botge-api/app/v1`.
  let baseURL: URL
  /// Provides and renews the bearer token.
  private let session: AuthSession
  /// Sends requests.
  private let transport: any HTTPTransport

  /// Creates a client for one deployment.
  ///
  /// - Parameters:
  ///   - baseURL: The app API base URL.
  ///   - session: Provides and renews the bearer token.
  ///   - transport: Sends requests.
  public init(baseURL: URL, session: AuthSession, transport: any HTTPTransport) {
    self.baseURL = baseURL
    self.session = session
    self.transport = transport
  }

  /// Lists the servers the user shares with Botge, sorted by name.
  ///
  /// - Returns: The shared servers.
  /// - Throws: ``APIError`` for rejected, failed, or malformed requests.
  public func guilds() async throws(APIError) -> [SharedGuild] {
    let list: SharedGuildList = try await post("guilds", body: [String: String]())
    return list.guilds
  }

  /// Posts `body` as JSON to `path` and decodes the answer.
  ///
  /// - Parameters:
  ///   - path: The route below the API base URL.
  ///   - body: The JSON request body.
  /// - Returns: The decoded response.
  /// - Throws: ``APIError/signedOut`` when the token cannot be renewed, and other ``APIError``
  ///   cases for failed, rejected, or malformed requests.
  func post<Response: Decodable>(_ path: String, body: some Encodable & Sendable)
    async throws(APIError) -> Response
  {
    let data = try await send(path, body: body, renewed: false)
    guard let response = try? JSONDecoder().decode(Response.self, from: data) else {
      throw .malformedResponse
    }

    return response
  }

  /// Downloads `url` below the API with the bearer token, renewing it once after `oauth_expired`.
  ///
  /// Botge serves Guess round images only this way, to players seated in the room. The answer is
  /// never stored, since round images change every round.
  ///
  /// - Parameter url: A round image URL below the API's `game/image/`, such as one from
  ///   ``GameClient/imageURL(for:)``.
  /// - Returns: The response body.
  /// - Throws: ``APIError/rejected(_:)`` without sending anything for any other URL, otherwise
  ///   ``APIError`` as described for ``post(_:body:)``.
  func authorizedData(at url: URL) async throws(APIError) -> Data {
    let images = baseURL.appending(path: "game/image").standardized.absoluteString + "/"
    let target = url.standardized.absoluteString
    guard target.count > images.count, target.hasPrefix(images) else {
      throw .rejected("Round images load only from Botge.")
    }

    return try await send(renewed: false) { token in
      var request = URLRequest(url: url, cachePolicy: .reloadIgnoringLocalCacheData)
      request.setValue("Bearer \(token)", forHTTPHeaderField: "Authorization")
      return request
    }
  }

  /// Posts `body` as JSON to `path`, renewing the token and retrying once after `oauth_expired`.
  ///
  /// - Parameters:
  ///   - path: The route below the API base URL.
  ///   - body: The JSON request body.
  ///   - renewed: Whether the token was already renewed for this request.
  /// - Returns: The successful response body.
  /// - Throws: ``APIError`` as described for ``post(_:body:)``.
  private func send(_ path: String, body: some Encodable & Sendable, renewed: Bool)
    async throws(APIError) -> Data
  {
    let url = baseURL.appending(path: path)
    let encoded = try? JSONEncoder().encode(body)
    return try await send(renewed: renewed) { token in
      var request = URLRequest(url: url)
      request.httpMethod = "POST"
      request.setValue("application/json", forHTTPHeaderField: "Content-Type")
      request.setValue("Bearer \(token)", forHTTPHeaderField: "Authorization")
      request.httpBody = encoded
      return request
    }
  }

  /// Sends one request, renewing the token and retrying once after `oauth_expired`.
  ///
  /// - Parameters:
  ///   - renewed: Whether the token was already renewed for this request.
  ///   - makeRequest: Builds the request that carries the given bearer token.
  /// - Returns: The successful response body.
  /// - Throws: ``APIError`` as described for ``post(_:body:)``.
  private func send(renewed: Bool, _ makeRequest: (String) -> URLRequest)
    async throws(APIError) -> Data
  {
    let token = try await bearer(renew: renewed)
    let data: Data
    let response: URLResponse
    do {
      (data, response) = try await transport.data(for: makeRequest(token))
    } catch {
      throw .network
    }
    guard let status = (response as? HTTPURLResponse)?.statusCode else {
      throw .malformedResponse
    }

    if HTTPStatus.success.contains(status) {
      return data
    }

    let failure = try? JSONDecoder().decode(APIErrorBody.self, from: data)
    if status == Self.unauthorizedStatus {
      guard failure?.code == Self.expiredCode, !renewed else {
        throw .signedOut
      }

      return try await send(renewed: true, makeRequest)
    }
    throw APIError(status: status, message: failure?.message ?? "")
  }

  /// Returns a current token, renewing it first when `renew` is set.
  ///
  /// - Throws: ``APIError/signedOut`` when the session has no usable token and
  ///   ``APIError/network`` when renewal cannot reach Discord.
  private func bearer(renew: Bool) async throws(APIError) -> String {
    do {
      if renew {
        return try await session.renew().accessToken
      }

      return try await session.accessToken()
    } catch AuthSessionError.signedOut {
      throw .signedOut
    } catch {
      throw .network
    }
  }
}
