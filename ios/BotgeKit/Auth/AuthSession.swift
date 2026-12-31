public import Foundation
internal import BotgeClientFFI

/// Owns the signed-in user's Discord tokens: login exchange, renewal, persistence and logout.
///
/// Concurrent callers that need a fresh token share one renewal request. Tokens live only in the
/// ``SecretStore``; nothing is written to preferences or logs.
public actor AuthSession {
  /// The secret store key holding the encoded ``OAuthTokens``.
  public static let tokenKey = "discord.tokens"
  /// Early renewal margin in seconds, matching the Activity.
  private static let expiryMarginSeconds: UInt32 = 30

  /// Builds token, refresh and revoke requests.
  private let oauth: DiscordOAuth
  /// Sends requests to Discord.
  private let transport: any HTTPTransport
  /// Persists tokens between runs.
  private let store: any SecretStore
  /// Current time; injected so tests control expiry.
  private let clock: @Sendable () -> Date
  /// Core session reducer handling expiry checks and sign-out fencing.
  private let handle: AuthSessionHandle
  /// Number of callers currently awaiting an in-flight token renewal.
  private(set) var renewalWaiters = 0
  /// The renewal in flight, shared by concurrent callers.
  private var renewal: Task<OAuthTokens, any Error>?

  /// Whether tokens are available, from this run or the Keychain.
  public var isSignedIn: Bool {
    handle.isSignedIn()
  }

  /// Creates a session and restores tokens saved by an earlier run, if any.
  ///
  /// Unreadable saved tokens are discarded, which signs the user out.
  ///
  /// - Parameters:
  ///   - oauth: Builds Discord token requests.
  ///   - transport: Sends requests to Discord.
  ///   - store: Persists tokens between runs.
  ///   - clock: Returns the current time; tests fix it.
  public init(
    oauth: DiscordOAuth,
    transport: any HTTPTransport,
    store: any SecretStore,
    clock: @escaping @Sendable () -> Date = Date.init
  ) {
    self.oauth = oauth
    self.transport = transport
    self.store = store
    self.clock = clock
    handle = AuthSessionHandle(marginSecs: Self.expiryMarginSeconds)
    let savedData = try? store.read(Self.tokenKey)
    if let savedData, let saved = try? JSONDecoder().decode(OAuthTokens.self, from: savedData) {
      handle.signIn(tokens: CoreBridge.ffiOAuthTokens(from: saved))
    }
  }

  /// Exchanges an authorization code from the login sheet and saves the tokens.
  ///
  /// - Parameters:
  ///   - code: The authorization code from Discord's redirect.
  ///   - pkce: The pair whose challenge started the login.
  /// - Throws: ``LoginFailure`` when Discord rejects the code or cannot be reached, and
  ///   ``SecretStoreError`` when the Keychain refuses the tokens.
  public func signIn(code: String, pkce: PKCE) async throws {
    let request = oauth.tokenRequest(code: code, pkce: pkce)
    let issued = try await exchange(request)
    try persist(issued)
    handle.signIn(tokens: CoreBridge.ffiOAuthTokens(from: issued))
  }

  /// Returns an access token that is valid for at least 30 more seconds, renewing it if needed.
  ///
  /// - Throws: ``AuthSessionError/signedOut`` without tokens, after a sign-out during the
  ///   refresh, or when the refresh token is rejected, which signs the user out; otherwise
  ///   ``LoginFailure`` when renewal fails.
  public func accessToken() async throws -> String {
    let nowSecs = UInt64(max(0, clock().timeIntervalSince1970))
    switch handle.ensureValidToken(nowSecs: nowSecs) {
    case let .ready(accessToken):
      return accessToken

    case let .startRefresh(refreshToken, epoch):
      return try await runRenewal(refreshToken: refreshToken, epoch: epoch).accessToken

    case .awaitInFlightRefresh:
      return try await awaitRenewal().accessToken

    case .needsSignIn:
      discardStore()
      throw AuthSessionError.signedOut
    }
  }

  /// Renews the tokens even if they look valid, after the API reported an expired token.
  ///
  /// Discord may rotate the refresh token, so the renewed pair replaces the old one in memory
  /// before it is saved: when saving fails, the next call uses it instead of the spent token.
  ///
  /// - Returns: The renewed tokens.
  /// - Throws: ``AuthSessionError/signedOut`` without tokens, after a sign-out during the
  ///   refresh, or when the refresh token is rejected, which signs the user out;
  ///   ``SecretStoreError`` when the renewed tokens cannot be saved, though they are still used
  ///   until the app ends; otherwise ``LoginFailure`` when renewal fails.
  @discardableResult
  public func renew() async throws -> OAuthTokens {
    if renewal != nil {
      return try await awaitRenewal()
    }

    switch handle.forceRefresh() {
    case let .startRefresh(refreshToken, epoch):
      return try await runRenewal(refreshToken: refreshToken, epoch: epoch)

    case .awaitInFlightRefresh:
      return try await awaitRenewal()

    case .ready, .needsSignIn:
      discardStore()
      throw AuthSessionError.signedOut
    }
  }

  /// Deletes the saved tokens, then revokes the access token at Discord when possible.
  ///
  /// The Keychain item is deleted before the session forgets the tokens, so a failed delete
  /// leaves the user signed in, now and on the next launch, instead of signing them back in later.
  /// Revocation is best effort: logout completes offline, and the token then expires on its own.
  ///
  /// - Throws: ``SecretStoreError`` when the Keychain item cannot be deleted; nothing is revoked.
  public func signOut() async throws {
    try store.delete(Self.tokenKey)
    let accessToken = handle.signOut()
    if let accessToken {
      _ = try? await transport.data(for: oauth.revokeRequest(token: accessToken))
    }
  }

  /// Waits on the active renewal task, tracking the waiter count.
  ///
  /// - Returns: The renewed tokens.
  /// - Throws: ``AuthSessionError/signedOut`` when the refresh token was rejected, or the error
  ///   from the in-flight renewal.
  private func awaitRenewal() async throws -> OAuthTokens {
    guard let renewal else {
      throw AuthSessionError.signedOut
    }

    renewalWaiters += 1
    defer { renewalWaiters -= 1 }
    do {
      return try await renewal.value
    } catch LoginFailure.rejected {
      throw AuthSessionError.signedOut
    }
  }

  /// Executes a single-flight token refresh for `epoch`.
  ///
  /// - Parameters:
  ///   - refreshToken: The refresh token to exchange.
  ///   - epoch: The session epoch fencing this refresh against sign-out.
  /// - Returns: The renewed tokens.
  /// - Throws: ``AuthSessionError/signedOut``, ``SecretStoreError``, or ``LoginFailure``.
  private func runRenewal(refreshToken: String, epoch: UInt64) async throws -> OAuthTokens {
    let request = oauth.refreshRequest(refreshToken: refreshToken)
    let task = Task { try await exchange(request) }
    renewal = task
    defer { renewal = nil }
    do {
      let renewed = try await task.value
      guard let applied = handle.completeRefresh(
        epoch: epoch,
        newTokens: CoreBridge.ffiOAuthTokens(from: renewed)
      ) else {
        throw AuthSessionError.signedOut
      }

      let mapped = CoreBridge.oauthTokens(from: applied)
      try persist(mapped)
      return mapped
    } catch LoginFailure.rejected {
      _ = handle.failRefresh(epoch: epoch, rejected: true)
      discardStore()
      throw AuthSessionError.signedOut
    } catch {
      _ = handle.failRefresh(epoch: epoch, rejected: false)
      throw error
    }
  }

  /// Sends a token request and decodes the answer.
  ///
  /// - Parameter request: A token, refresh, or revoke request.
  /// - Returns: The tokens Discord issued.
  /// - Throws: ``LoginFailure`` for transport errors and rejected or malformed answers.
  private func exchange(_ request: URLRequest) async throws(LoginFailure) -> OAuthTokens {
    let data: Data
    let response: URLResponse
    do {
      (data, response) = try await transport.data(for: request)
    } catch {
      throw LoginFailure(authenticationError: error)
    }
    return try DiscordOAuth.tokens(from: data, response: response, now: clock())
  }

  /// Persists tokens to the secret store.
  ///
  /// - Parameter tokens: The tokens to store.
  /// - Throws: An encoding error or ``SecretStoreError`` when the tokens cannot be stored.
  private func persist(_ tokens: OAuthTokens) throws {
    let data = try JSONEncoder().encode(tokens)
    try store.write(data, for: Self.tokenKey)
  }

  /// Removes stored tokens on a best-effort basis after Discord rejects them.
  private func discardStore() {
    try? store.delete(Self.tokenKey)
  }
}
