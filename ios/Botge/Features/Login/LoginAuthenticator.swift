import Foundation
import SwiftUI

/// Shows Discord's login page and returns its redirect: the system sheet, or a UI-test fixture.
typealias LoginAuthenticator = @Sendable (URL, String) async throws -> URL

extension EnvironmentValues {
  /// Replaces the system login sheet when set; only UI-test fixtures set it.
  @Entry var loginAuthenticator: LoginAuthenticator?
}

extension View {
  /// Applies the UI-test stand-ins for the unlock prompt and the login sheet in debug builds.
  ///
  /// - Returns: The view, unchanged outside UI tests.
  func fixtureOverrides() -> some View {
    #if DEBUG
    let environment = ProcessInfo.processInfo.environment
    return self
      .environment(
        \.ownerAuthentication,
        UITestSupport.ownerAuthentication(in: environment) ?? .device
      )
      .environment(\.loginAuthenticator, UITestSupport.loginAuthenticator(in: environment))
    #else
    return self
    #endif
  }
}
