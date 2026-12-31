@testable import BotgeKit
import BotgeClientFFI
import Foundation
import Testing

struct OAuthParityTests {
  private struct TokenExpected: Decodable {
    let kind: String
    let accessToken: String?
    let refreshToken: String?
    let expiresAt: UInt64?
    let scope: String?
    let error: String?
  }

  private struct TokenResponseCase: Decodable {
    let status: UInt16
    let body: String
    let nowSecs: UInt64
    let expected: TokenExpected
  }

  private struct ActivityExpected: Decodable {
    let kind: String
    let value: String?
    let expiresAtMs: UInt64?
    let errorKind: String?
  }

  private struct ActivityTokenCase: Decodable {
    let status: UInt16
    let body: String
    let nowMs: UInt64
    let expected: ActivityExpected
  }

  private struct CallbackExpected: Decodable {
    let kind: String
    let code: String?
    let error: String?
  }

  private struct CallbackCase: Decodable {
    let redirectUrl: String
    let expectedState: String
    let expected: CallbackExpected
  }

  private struct SessionTrace: Decodable {
    let name: String
    let steps: [OAuthSessionStep]
  }

  private struct Traces: Decodable {
    let tokenResponses: [TokenResponseCase]
    let activityTokens: [ActivityTokenCase]
    let callbacks: [CallbackCase]
    let sessionTraces: [SessionTrace]
  }

  private static func loadTraces() throws -> Traces {
    try JSONDecoder().decode(
      Traces.self,
      from: SharedFixture.data("parity/oauth-traces.json")
    )
  }

  @Test
  func `token response parity vectors decode and classify errors`() throws {
    for item in try Self.loadTraces().tokenResponses {
      do {
        let tokens = try parseDiscordTokenResponse(
          status: item.status,
          body: item.body,
          nowSecs: item.nowSecs
        )
        #expect(item.expected.kind == "ok")
        #expect(tokens.accessToken == item.expected.accessToken)
        #expect(tokens.refreshToken == item.expected.refreshToken)
        #expect(tokens.expiresAt == item.expected.expiresAt)
        #expect(tokens.scope == item.expected.scope)
      } catch let BotgeCoreError.Token(kind, _) {
        #expect(item.expected.kind == "err")
        #expect(Self.tokenErrorName(kind) == item.expected.error)
      }
    }
  }

  @Test
  func `activity tokens and OAuth callbacks match parity vectors`() throws {
    let traces = try Self.loadTraces()
    for item in traces.activityTokens {
      do {
        let token = try parseActivityAccessToken(
          status: item.status,
          body: item.body,
          nowMs: item.nowMs
        )
        #expect(item.expected.kind == "ok")
        #expect(token.value == item.expected.value)
        #expect(token.expiresAtMs == item.expected.expiresAtMs)
      } catch let BotgeCoreError.Api(kind, _) {
        #expect(item.expected.kind == "err")
        #expect(Self.apiErrorName(kind) == item.expected.errorKind)
      }
    }
    for item in traces.callbacks {
      do {
        let code = try validateOauthCallback(
          redirectUrl: item.redirectUrl,
          expectedState: item.expectedState
        )
        #expect(item.expected.kind == "ok")
        #expect(code == item.expected.code)
      } catch let BotgeCoreError.OAuthCallback(kind, _) {
        #expect(item.expected.kind == "err")
        #expect(Self.callbackErrorName(kind) == item.expected.error)
      }
    }
  }

  @Test
  func `session reducer traces match parity vectors`() throws {
    for trace in try Self.loadTraces().sessionTraces {
      let handle = AuthSessionHandle(marginSecs: 30)
      for step in trace.steps {
        try applySessionStep(step, on: handle, traceName: trace.name)
      }
    }
  }

  private func applySessionStep(
    _ step: OAuthSessionStep,
    on handle: AuthSessionHandle,
    traceName: String
  )
    throws
  {
    switch step.operation {
    case "signIn":
      let tokens = try BotgeClientFFI.OAuthTokens(
        accessToken: #require(step.accessToken),
        refreshToken: step.refreshToken,
        expiresAt: #require(step.expiresAt),
        scope: "identify"
      )
      handle.signIn(tokens: tokens)
      #expect(handle.isSignedIn() == step.expectedSignedIn)

    case "ensureValidToken":
      let outcome = try handle.ensureValidToken(nowSecs: #require(step.nowSecs))
      assertOutcome(outcome, step: step, traceName: traceName)

    case "forceRefresh":
      assertOutcome(handle.forceRefresh(), step: step, traceName: traceName)

    case "completeRefresh":
      let tokens = try BotgeClientFFI.OAuthTokens(
        accessToken: #require(step.accessToken),
        refreshToken: step.refreshToken,
        expiresAt: #require(step.expiresAt),
        scope: "identify"
      )
      let applied = try handle.completeRefresh(epoch: #require(step.epoch), newTokens: tokens)
      #expect((applied != nil) == step.expectedApplied, "\(traceName)")

    case "signOut":
      #expect(handle.signOut() == step.expectedRevokedToken, "\(traceName)")
      #expect(handle.isSignedIn() == step.expectedSignedIn, "\(traceName)")

    case "shouldRetryOAuthExpired":
      #expect(handle.shouldRetryOauthExpired() == step.expectedRetry, "\(traceName)")

    default:
      Issue.record("Unexpected OAuth trace op: \(step.operation)")
    }
  }

  private func assertOutcome(
    _ outcome: EnsureTokenOutcome,
    step: OAuthSessionStep,
    traceName: String
  ) {
    switch outcome {
    case let .ready(accessToken):
      #expect(step.expectedAction == "ready", "\(traceName)")
      #expect(accessToken == step.expectedToken, "\(traceName)")

    case let .startRefresh(_, epoch):
      #expect(step.expectedAction == "start_refresh", "\(traceName)")
      #expect(epoch == step.expectedEpoch, "\(traceName)")

    case let .awaitInFlightRefresh(epoch, waiters):
      #expect(step.expectedAction == "await_in_flight_refresh", "\(traceName)")
      #expect(epoch == step.expectedEpoch, "\(traceName)")
      #expect(waiters == step.expectedWaiters, "\(traceName)")

    case .needsSignIn:
      #expect(step.expectedAction == "needs_sign_in", "\(traceName)")
    }
  }

  private static func tokenErrorName(_ kind: TokenErrorKind) -> String {
    switch kind {
    case .rejected:
      "rejected"

    case .rateLimited:
      "rate_limited"

    case .unavailable:
      "unavailable"

    case .malformed:
      "malformed"
    }
  }

  private static func apiErrorName(_ kind: ApiErrorKind) -> String {
    switch kind {
    case .oAuthExpired:
      "oauth_expired"

    case .malformed:
      "malformed"

    default:
      "other"
    }
  }

  private static func callbackErrorName(_ kind: OAuthCallbackErrorKind) -> String {
    switch kind {
    // swiftformat:disable:next acronyms
    case .invalidUrl:
      "invalid_url"

    case .denied:
      "denied"

    case .stateMismatch:
      "state_mismatch"

    case .missingCode:
      "missing_code"
    }
  }
}
