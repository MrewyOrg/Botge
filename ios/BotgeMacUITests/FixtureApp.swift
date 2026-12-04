import XCTest

/// Launches the Mac app with offline fixtures and finds its common controls.
@MainActor
enum FixtureApp {
  /// How long to wait for the app to react.
  static let timeout: TimeInterval = 10
  /// The fixture server the user administers.
  static let server = "100000000000000001"

  /// Launches the app with fixtures and `environment`.
  ///
  /// - Parameter environment: Extra fixture switches, such as `BOTGE_UI_TEST_LOGIN`.
  /// - Returns: The running app.
  static func launch(_ environment: [String: String] = [:]) -> XCUIApplication {
    let app = XCUIApplication()
    app.launchEnvironment = environment
    app.launchEnvironment["BOTGE_UI_TEST"] = "1"
    app.launch()
    app.activate()
    return app
  }

  /// Launches signed in and picks the fixture server.
  ///
  /// - Returns: The app showing the Emotes section.
  static func launchWithServer() -> XCUIApplication {
    let app = launch()
    let row = app.buttons["server.\(server)"]
    XCTAssertTrue(row.waitForExistence(timeout: timeout))
    row.click()
    XCTAssertTrue(app.buttons["emote.Kappa"].waitForExistence(timeout: timeout))
    return app
  }

  /// Any element with `identifier`, whatever its type.
  ///
  /// - Parameters:
  ///   - identifier: The accessibility identifier.
  ///   - app: The running app.
  /// - Returns: The first match.
  static func element(_ identifier: String, in app: XCUIApplication) -> XCUIElement {
    app.descendants(matching: .any)[identifier].firstMatch
  }
}
