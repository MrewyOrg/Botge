#if DEBUG
import AuthenticationServices
import BotgeKit
import Foundation
import Synchronization

/// Debug-only fixtures that let UI tests run without Discord or the network.
///
/// Enabled by the `BOTGE_UI_TEST` environment variable from the test plans. Release builds do not
/// contain this type.
enum UITestSupport {
  /// The authorization code the fixture login returns and ``FixtureTransport`` accepts.
  nonisolated static let loginCode = "botge-ui-test"

  /// A model whose session is signed in with fixture tokens, or `nil` outside UI tests.
  ///
  /// - Parameter environment: The process environment to read test flags from.
  /// - Returns: A signed-in fixture model, or `nil` outside UI tests.
  static func makeModel(in environment: [String: String]) -> AppModel? {
    guard environment["BOTGE_UI_TEST"] == "1" else {
      return nil
    }

    // Each UI test starts without a saved server choice, and with App Lock only when asked.
    UserDefaults.standard.removeObject(forKey: PreferenceKey.defaultGuildID)
    UserDefaults.standard.set(
      environment["BOTGE_UI_TEST_APP_LOCK"] == "1",
      forKey: PreferenceKey.appLock
    )
    // Mac windows open at their default size instead of the size a person or test left.
    let defaults = UserDefaults.standard
    defaults.dictionaryRepresentation()
      .keys
      .filter { $0.hasPrefix("NSWindow Frame") }
      .forEach(defaults.removeObject(forKey:))
    return fixtureModel(
      signedIn: environment["BOTGE_UI_TEST_SIGNED_OUT"] != "1",
      transport: FixtureTransport(),
      sockets: FixtureSockets()
    )
  }

  /// A model that answers from fixtures and never reaches the network.
  ///
  /// - Parameters:
  ///   - signedIn: Whether fixture tokens are stored, so the model restores a login.
  ///   - transport: Answers requests.
  ///   - sockets: Opens WebSocket connections.
  /// - Returns: A fixture model in the ``AppModel/Phase/restoring`` phase.
  static func fixtureModel(
    signedIn: Bool,
    transport: any HTTPTransport,
    sockets: any SocketConnecting
  )
    -> AppModel
  {
    fixtureModel(
      signedIn: signedIn,
      transport: transport,
      sockets: sockets,
      snapshots: SnapshotCache(
        directory: FileManager.default.temporaryDirectory.appending(path: UUID().uuidString)
      )
    )
  }

  /// A model that answers from fixtures and never reaches the network.
  ///
  /// - Parameters:
  ///   - signedIn: Whether fixture tokens are stored, so the model restores a login.
  ///   - transport: Answers requests.
  ///   - sockets: Opens WebSocket connections.
  ///   - snapshots: Cache for offline emote lists.
  /// - Returns: A fixture model in the ``AppModel/Phase/restoring`` phase.
  static func fixtureModel(
    signedIn: Bool,
    transport: any HTTPTransport,
    sockets: any SocketConnecting,
    snapshots: SnapshotCache
  )
    -> AppModel
  {
    let store = MemorySecretStore()
    if signedIn {
      let tokens = OAuthTokens(
        accessToken: "fixture",
        refreshToken: "fixture",
        expiresAt: .distantFuture,
        scope: DiscordOAuth.scope
      )
      try? store.write(JSONEncoder().encode(tokens), for: AuthSession.tokenKey)
    }
    return AppModel(
      configuration: Result(catching: fixtureConfiguration),
      transport: transport,
      store: store,
      urlCache: URLCache(memoryCapacity: 0, diskCapacity: 0),
      sockets: sockets,
      snapshots: snapshots
    )
  }

  /// A stand-in for the system unlock prompt, chosen by `BOTGE_UI_TEST_UNLOCK`.
  ///
  /// `approve` always succeeds, `refuse` always fails, and `refuse-once` fails the first prompt
  /// and succeeds after it.
  ///
  /// - Parameter environment: The process environment.
  /// - Returns: The fixture authentication, or `nil` to use the device's own prompt.
  static func ownerAuthentication(in environment: [String: String]) -> OwnerAuthentication? {
    guard environment["BOTGE_UI_TEST"] == "1", let mode = environment["BOTGE_UI_TEST_UNLOCK"] else {
      return nil
    }

    let refusals = Mutex(mode == "refuse-once" ? 1 : 0)
    return OwnerAuthentication(
      method: { UnlockMethod(name: "Touch ID", symbol: "touchid") },
      isAvailable: { true },
      authenticate: { _ in
        let refused = refusals.withLock { remaining in
          defer { remaining = max(remaining - 1, 0) }
          return remaining > 0
        }
        return mode != "refuse" && !refused
      }
    )
  }

  /// A stand-in for Discord's login sheet, chosen by `BOTGE_UI_TEST_LOGIN`.
  ///
  /// `approve` returns Discord's redirect with ``loginCode`` and the request's state; `cancel`
  /// fails as if the user closed the sheet.
  ///
  /// - Parameter environment: The process environment.
  /// - Returns: The fixture login, or `nil` to use the system sheet.
  static func loginAuthenticator(in environment: [String: String]) -> LoginAuthenticator? {
    guard environment["BOTGE_UI_TEST"] == "1", let mode = environment["BOTGE_UI_TEST_LOGIN"] else {
      return nil
    }

    return { url, scheme in
      guard mode == "approve" else {
        throw ASWebAuthenticationSessionError(.canceledLogin)
      }

      let request = URLComponents(url: url, resolvingAgainstBaseURL: false)
      var redirect = URLComponents()
      redirect.scheme = scheme
      redirect.path = "/authorize/callback"
      redirect.queryItems = [
        URLQueryItem(name: "code", value: loginCode),
        URLQueryItem(name: "state", value: request?.queryItems?.first { $0.name == "state" }?.value)
      ]
      guard let callback = redirect.url else {
        throw URLError(.badURL)
      }

      return callback
    }
  }

  /// Loopback configuration that never reaches a real server.
  ///
  /// - Returns: Loopback values that never reach a real server.
  /// - Throws: Never in practice; the fixed values are valid.
  private static func fixtureConfiguration() throws(ConfigurationError) -> AppConfiguration {
    try AppConfiguration(
      apiBaseURL: "http://127.0.0.1:9/app/v1",
      discordApplicationID: "100000000000000001",
      allowsLocalHTTP: true
    )
  }
}
#endif
