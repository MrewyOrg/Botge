import BotgeKit
import Foundation
import Observation

/// App-wide state: deployment configuration, the Discord session and shared services.
@Observable
final class AppModel {
  /// Where the user is in the sign-in flow.
  enum Phase: Equatable {
    /// The build has no valid deployment values; login is impossible.
    case misconfigured(ConfigurationError)
    /// Checking the Keychain for a saved login; nothing is shown yet.
    case restoring
    /// Waiting for Discord login.
    case signedOut
    /// Tokens are available.
    case signedIn
  }

  #if DEBUG
  /// Whether the API may use plain HTTP to a local network host: yes in development builds.
  static let allowsLocalHTTP = true
  #else
  /// Whether the API may use plain HTTP to a local network host: never in release builds,
  /// since requests carry the user's Discord token.
  static let allowsLocalHTTP = false
  #endif

  /// The current step of the sign-in flow.
  private(set) var phase: Phase
  /// The last login failure to show, cleared when a new attempt starts.
  private(set) var loginFailure: LoginFailure?
  /// Whether a login is in progress; the login button is disabled meanwhile.
  private(set) var isSigningIn = false
  /// Servers the user shares with Botge; empty until ``hasLoadedGuilds``.
  private(set) var guilds: [SharedGuild] = []
  /// Whether ``guilds`` holds a loaded list.
  private(set) var hasLoadedGuilds = false
  /// Why the server list could not load, if it failed.
  private(set) var guildsFailure: APIError?
  /// Whether a Guess match is running; the Emotes tab hides its emotes meanwhile.
  var isPlayingGuess = false
  /// Whether the Server tab has edits that are not saved yet.
  var hasUnsavedServerChanges = false
  /// The selected tab; App Intents change it to open a feature.
  var selectedTab: AppSection = .emotes
  /// A search from an App Intent that the Emotes tab has not applied yet.
  var pendingSearch: String?
  /// Whether the Find command asked the Emotes search field to take focus.
  var isSearchFocusRequested = false
  /// Whether the last logout could not remove the saved login, so the user is still signed in.
  var signOutFailed = false

  /// OAuth request builder, or `nil` when the build is misconfigured.
  let oauth: DiscordOAuth?
  /// The Discord token session, or `nil` when the build is misconfigured.
  let session: AuthSession?
  /// The Botge app API client, or `nil` when the build is misconfigured.
  let api: BotgeAPI?
  /// Shared emote image loader.
  let imageLoader: EmoteImageLoader
  /// Disk and memory cache behind every image download.
  let urlCache: URLCache
  /// The last emote lists, shown at once on the next launch.
  let snapshots: SnapshotCache
  /// Opens catalog and game WebSocket connections.
  let sockets: any SocketConnecting
  /// Fetches public 7TV discovery pages.
  let discovery: SevenTVDiscovery

  /// Creates a model from validated configuration and injected services.
  ///
  /// - Parameters:
  ///   - configuration: Validated deployment values, or why they are invalid.
  ///   - transport: Sends Discord and Botge requests.
  ///   - store: Keeps the Discord tokens.
  ///   - urlCache: Caches downloaded images.
  ///   - sockets: Opens WebSocket connections.
  ///   - snapshots: Keeps the last emote lists for the next launch.
  init(
    configuration: Result<AppConfiguration, ConfigurationError>,
    transport: any HTTPTransport,
    store: any SecretStore,
    urlCache: URLCache,
    sockets: any SocketConnecting,
    snapshots: SnapshotCache
  ) {
    self.urlCache = urlCache
    self.snapshots = snapshots
    self.sockets = sockets
    discovery = SevenTVDiscovery(transport: transport)
    imageLoader = EmoteImageLoader(transport: transport)
    switch configuration {
    case let .success(values):
      let client = DiscordOAuth(applicationID: values.discordApplicationID)
      let tokens = AuthSession(oauth: client, transport: transport, store: store)
      oauth = client
      session = tokens
      api = BotgeAPI(baseURL: values.apiBaseURL, session: tokens, transport: transport)
      phase = .restoring

    case let .failure(error):
      oauth = nil
      session = nil
      api = nil
      phase = .misconfigured(error)
    }
  }

  deinit {
    // The model lives for the whole app run; its services need no explicit teardown.
  }

  /// Builds the production model from the bundle's Info.plist and shared caches.
  ///
  /// - Returns: A model for this app run, or the UI-test fixture model in debug UI tests.
  static func makeLive() -> AppModel {
    makeLive(environment: ProcessInfo.processInfo.environment)
  }

  /// Builds the production model from the bundle's Info.plist and shared caches.
  ///
  /// - Parameter environment: The process environment used to check UI-test flags.
  /// - Returns: A model for this app run, or the UI-test fixture model in debug UI tests.
  static func makeLive(environment: [String: String]) -> AppModel {
    #if DEBUG
    if let model = UITestSupport.makeModel(in: environment) {
      return model
    }
    #endif
    let cache = URLCache(memoryCapacity: 16 << 20, diskCapacity: 256 << 20)
    let sessionConfiguration = URLSessionConfiguration.default
    sessionConfiguration.urlCache = cache
    sessionConfiguration.requestCachePolicy = .useProtocolCachePolicy
    sessionConfiguration.waitsForConnectivity = false
    let result = Result { () throws(ConfigurationError) in
      try AppConfiguration(bundle: .main, allowsLocalHTTP: allowsLocalHTTP)
    }
    let urlSession = URLSession(configuration: sessionConfiguration)
    return AppModel(
      configuration: result,
      transport: urlSession,
      store: KeychainStore(service: keychainService(in: .main)),
      urlCache: cache,
      sockets: urlSession,
      snapshots: .standard()
    )
  }

  /// The Keychain service that holds the Discord tokens: the bundle identifier.
  ///
  /// - Parameter bundle: The app bundle.
  /// - Returns: The bundle identifier, or `Botge` for a bundle without one.
  static func keychainService(in bundle: Bundle) -> String {
    bundle.bundleIdentifier ?? "Botge"
  }

  /// The model for App Intents' dependency manager, with the saved login restored first, so
  /// an intent that launches the app sees the signed-in state.
  ///
  /// - Returns: This model.
  func intentDependency() async -> AppModel {
    await restore()
    return self
  }

  /// Restores a saved session at launch.
  func restore() async {
    guard phase == .restoring, let session else {
      return
    }

    phase = await session.isSignedIn ? .signedIn : .signedOut
  }

  /// Runs the Discord login sheet and exchanges the code.
  ///
  /// - Parameter authenticate: Opens `url` in the system login sheet and returns Discord's
  ///   redirect; supplied by the view's `webAuthenticationSession`.
  func signIn(authenticate: (URL, String) async throws -> URL) async {
    guard let oauth, let session, !isSigningIn else {
      return
    }

    isSigningIn = true
    loginFailure = nil
    defer { isSigningIn = false }
    let pkce = PKCE.random()
    let state = PKCE.makeToken()
    do {
      let callback = try await authenticate(
        oauth.authorizationURL(pkce: pkce, state: state),
        oauth.callbackScheme
      )
      let code = try oauth.authorizationCode(from: callback, expectedState: state)
      try await session.signIn(code: code, pkce: pkce)
      phase = .signedIn
    } catch {
      let failure = LoginFailure(authenticationError: error)
      loginFailure = failure == .cancelled ? nil : failure
    }
  }

  /// Deletes and revokes the Discord tokens, then returns to the login screen.
  ///
  /// When the Keychain refuses the delete, the user stays signed in and ``signOutFailed`` is set,
  /// so the next launch does not sign them back in unexpectedly.
  func signOut() async {
    do {
      try await session?.signOut()
    } catch {
      if await session?.isSignedIn == true {
        signOutFailed = true
        return
      }
    }
    await imageLoader.clearMemory()
    await snapshots.removeAll()
    guilds = []
    hasLoadedGuilds = false
    guildsFailure = nil
    phase = .signedOut
  }

  /// Loads the servers the user shares with Botge.
  ///
  /// A rejected login returns to the login screen; other failures are kept in
  /// ``guildsFailure`` for the picker to show with a retry.
  func loadGuilds() async {
    guard let api else {
      return
    }

    guildsFailure = nil
    do {
      guilds = try await api.guilds()
      hasLoadedGuilds = true
    } catch .signedOut {
      await signOut()
    } catch {
      guildsFailure = error
    }
  }

  /// Creates the catalog watch for this deployment, or `nil` when the build is misconfigured.
  ///
  /// - Returns: A watch that reconnects with backoff.
  func makeCatalogWatch() -> CatalogWatch? {
    api.map { CatalogWatch(api: $0, connector: sockets) }
  }

  /// Creates a Guess room client, or `nil` when the build is misconfigured.
  ///
  /// - Returns: The client.
  func makeGameClient() -> GameClient? {
    api.map { GameClient(api: $0, connector: sockets) }
  }

  /// Opens the tab an app link for this build names, such as the Live Activity's Guess link.
  ///
  /// - Parameter url: The opened URL.
  func openAppLink(_ url: URL) {
    open(url, scheme: AppLink.scheme(in: .main))
  }

  /// Opens the tab an app link names; links for another scheme or an unknown tab do nothing.
  ///
  /// - Parameters:
  ///   - url: The opened URL, such as the Live Activity's Guess link.
  ///   - scheme: This build's URL scheme.
  func open(_ url: URL, scheme: String) {
    switch AppLink(url: url, scheme: scheme) {
    case .emotes:
      selectedTab = .emotes

    case .guess:
      selectedTab = .guess

    case nil:
      break
    }
  }

  /// Opens the Emotes tab and searches the selected server's emotes, for App Intents.
  ///
  /// - Parameter query: The search text.
  func search(_ query: String) {
    pendingSearch = query.trimmingCharacters(in: .whitespacesAndNewlines)
    selectedTab = .emotes
  }

  /// Clears the downloaded and decoded image caches and the saved emote lists.
  func clearImageCache() async {
    urlCache.removeAllCachedResponses()
    await imageLoader.clearMemory()
    await snapshots.removeAll()
  }
}
