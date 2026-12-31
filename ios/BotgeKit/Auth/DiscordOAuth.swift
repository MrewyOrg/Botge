public import Foundation
internal import BotgeClientFFI

/// Builds and interprets Discord OAuth2 requests for a public client using PKCE.
///
/// The app is a public client: it holds no client secret, so every code exchange carries the
/// PKCE verifier. Only the `identify` scope is requested; server membership comes from Botge.
public struct DiscordOAuth: Equatable, Sendable {
  /// The only scope Botge requests.
  public static let scope = "identify"

  /// The authorization page opened in the login sheet.
  static let authorizeURL: URL = .init(literal: "https://discord.com/oauth2/authorize")
  /// The code exchange and refresh endpoint.
  static let tokenURL: URL = .init(literal: "https://discord.com/api/v10/oauth2/token")
  /// The token revocation endpoint.
  static let revokeURL: URL = .init(literal: "https://discord.com/api/v10/oauth2/token/revoke")
  /// Prefix added by `BotgeCoreError.OAuthCallback` for denied errors.
  private static let deniedPrefix = "Discord authorization denied: "
  /// RFC 3986 unreserved characters, the only ones a form body leaves unescaped.
  private static let unreserved: CharacterSet = .init(
    charactersIn: "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-._~"
  )

  /// The Discord application (client) ID.
  public let applicationID: String

  /// The URL scheme Discord redirects to, registered in the app's Info.plist.
  public var callbackScheme: String {
    "discord-\(applicationID)"
  }

  /// The redirect URI registered on the Discord application.
  public var redirectURI: String {
    "\(callbackScheme):/authorize/callback"
  }

  /// Creates a client for a Discord application.
  ///
  /// - Parameter applicationID: The Discord application ID.
  public init(applicationID: String) {
    self.applicationID = applicationID
  }

  /// The authorization page URL opened in the system login sheet.
  ///
  /// - Parameters:
  ///   - pkce: The pair whose challenge the URL carries.
  ///   - state: A random value the callback must echo.
  /// - Returns: The URL to open in the login sheet.
  public func authorizationURL(pkce: PKCE, state: String) -> URL {
    Self.authorizationURL(
      endpoint: Self.authorizeURL.absoluteString,
      clientID: applicationID,
      redirectURI: redirectURI,
      pkce: pkce,
      state: state
    )
  }

  /// Builds an OAuth2 authorization URL against `endpoint`, falling back to ``authorizeURL``.
  ///
  /// - Parameters:
  ///   - endpoint: Authorization endpoint URL string.
  ///   - clientID: Discord application ID.
  ///   - redirectURI: Registered callback URI.
  ///   - pkce: PKCE challenge pair.
  ///   - state: Random OAuth state token.
  /// - Returns: The constructed URL, or ``authorizeURL`` if `endpoint` is invalid.
  static func authorizationURL(
    endpoint: String,
    clientID: String,
    redirectURI: String,
    pkce: PKCE,
    state: String
  )
    -> URL
  {
    // swiftformat:disable acronyms
    guard let built = try? buildAuthorizeUrl(
            authorizeEndpoint: endpoint,
            clientId: clientID,
            redirectUri: redirectURI,
            codeChallenge: pkce.challenge,
            state: state
          ),
          let url = URL(string: built)
    else {
      return authorizeURL
    }

    // swiftformat:enable acronyms

    return url
  }

  /// Extracts the authorization code from Discord's redirect.
  ///
  /// - Parameters:
  ///   - callback: The URL Discord redirected to.
  ///   - expectedState: The state sent with the request.
  /// - Returns: The authorization code.
  /// - Throws: ``LoginFailure/stateMismatch`` when `state` differs from `expectedState`,
  ///   ``LoginFailure/denied(_:)`` for an OAuth error, and ``LoginFailure/malformedResponse``
  ///   when the callback is not this application's redirect or has no code.
  public func authorizationCode(from callback: URL, expectedState: String) throws(LoginFailure)
    -> String
  {
    do {
      // swiftformat:disable acronyms
      return try validateOauthCallbackWithRedirect(
        redirectUrl: callback.absoluteString,
        expectedRedirect: redirectURI,
        expectedState: expectedState
      )
      // swiftformat:enable acronyms
    } catch let BotgeCoreError.OAuthCallback(kind, detail) {
      switch kind {
      case .stateMismatch:
        throw .stateMismatch

      case .denied:
        throw .denied(String(detail.trimmingPrefix(Self.deniedPrefix)))

      // swiftformat:disable:next acronyms
      case .invalidUrl, .missingCode:
        throw .malformedResponse
      }
    } catch {
      throw .malformedResponse
    }
  }

  /// The request that exchanges an authorization code and PKCE verifier for tokens.
  ///
  /// - Parameters:
  ///   - code: The authorization code.
  ///   - pkce: The pair whose challenge started the login.
  /// - Returns: A form-encoded `POST` to the token endpoint.
  public func tokenRequest(code: String, pkce: PKCE) -> URLRequest {
    // swiftformat:disable acronyms
    let pairs = buildTokenExchangeForm(
      clientId: applicationID,
      code: code,
      redirectUri: redirectURI,
      codeVerifier: pkce.verifier
    )
    // swiftformat:enable acronyms
    return formRequest(Self.tokenURL, pairs.map { ($0.key, $0.value) })
  }

  /// The request that renews tokens with a refresh token.
  ///
  /// - Parameter refreshToken: The refresh token Discord issued.
  /// - Returns: A form-encoded `POST` to the token endpoint.
  public func refreshRequest(refreshToken: String) -> URLRequest {
    // swiftformat:disable:next acronyms
    let pairs = buildRefreshForm(clientId: applicationID, refreshToken: refreshToken)
    return formRequest(Self.tokenURL, pairs.map { ($0.key, $0.value) })
  }

  /// The request that revokes a token at logout.
  ///
  /// - Parameter token: The access token to revoke.
  /// - Returns: A form-encoded `POST` to the revoke endpoint.
  public func revokeRequest(token: String) -> URLRequest {
    // swiftformat:disable:next acronyms
    let pairs = buildRevokeForm(clientId: applicationID, accessToken: token)
    return formRequest(Self.revokeURL, pairs.map { ($0.key, $0.value) })
  }

  /// Decodes a token endpoint response.
  ///
  /// - Parameters:
  ///   - data: The response body.
  ///   - response: The HTTP response.
  ///   - now: The time the response arrived, for the expiry date.
  /// - Returns: The issued tokens.
  /// - Throws: ``LoginFailure/rejected`` for a 4xx answer, ``LoginFailure/network`` for other
  ///   non-success statuses, and ``LoginFailure/malformedResponse`` when the body is invalid.
  public static func tokens(from data: Data, response: URLResponse, now: Date)
    throws(LoginFailure) -> OAuthTokens
  {
    guard let http = response as? HTTPURLResponse,
          let rawBody = String(bytes: data, encoding: .utf8)
    else {
      throw .malformedResponse
    }

    let nowSecs = UInt64(max(0, now.timeIntervalSince1970))
    let parsed: BotgeClientFFI.OAuthTokens
    do {
      parsed = try parseDiscordTokenResponse(
        status: UInt16(clamping: http.statusCode),
        body: rawBody,
        nowSecs: nowSecs
      )
    } catch let BotgeCoreError.Token(kind, _) {
      switch kind {
      case .rejected:
        throw .rejected

      case .rateLimited, .unavailable:
        throw .network

      case .malformed:
        throw .malformedResponse
      }
    } catch {
      throw .malformedResponse
    }

    guard let payload = try? JSONDecoder().decode(TokenResponse.self, from: data),
          payload.tokenType.caseInsensitiveCompare("Bearer") == .orderedSame
    else {
      throw .malformedResponse
    }

    return CoreBridge.oauthTokens(from: parsed)
  }

  private func formRequest(_ url: URL, _ fields: [(String, String)]) -> URLRequest {
    var request = URLRequest(url: url)
    request.httpMethod = "POST"
    request.setValue("application/x-www-form-urlencoded", forHTTPHeaderField: "Content-Type")
    request.setValue("application/json", forHTTPHeaderField: "Accept")
    request.httpBody = Data(Self.formBody(fields).utf8)
    return request
  }

  /// Encodes ordered fields as an `application/x-www-form-urlencoded` body.
  ///
  /// - Parameter fields: Names and values, in order.
  /// - Returns: `name=value` pairs joined by `&`, with everything but unreserved characters
  ///   percent-encoded.
  static func formBody(_ fields: [(String, String)]) -> String {
    fields
      .map { name, value in "\(escape(name))=\(escape(value))" }
      .joined(separator: "&")
  }

  /// Percent-encodes everything except unreserved characters.
  ///
  /// - Parameter text: A field name or value.
  /// - Returns: The encoded text; text Foundation cannot encode is sent unchanged.
  private static func escape(_ text: String) -> String {
    text.addingPercentEncoding(withAllowedCharacters: unreserved) ?? text
  }
}
