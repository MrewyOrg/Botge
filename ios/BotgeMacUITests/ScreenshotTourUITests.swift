import XCTest

/// Walks every Mac screen in light and dark mode at the smallest and a large window size, and
/// attaches a screenshot of each to the test results.
final class ScreenshotTourUITests: XCTestCase {
  deinit {
    // XCTest owns the test case lifecycle; nothing to release.
  }

  @MainActor
  func testLightSmall() {
    tour(appearance: "light", size: "720x480")
  }

  @MainActor
  func testLightLarge() {
    tour(appearance: "light", size: "1440x900")
  }

  @MainActor
  func testDarkSmall() {
    tour(appearance: "dark", size: "720x480")
  }

  @MainActor
  func testDarkLarge() {
    tour(appearance: "dark", size: "1440x900")
  }

  /// Captures every screen for one appearance and window size.
  ///
  /// - Parameters:
  ///   - appearance: `light` or `dark`.
  ///   - size: The window size, such as `720x480`.
  @MainActor
  private func tour(appearance: String, size: String) {
    let prefix = "\(appearance)-\(size)"
    let settings = ["BOTGE_UI_TEST_WINDOW": size]
    let arguments = ["-appearance", appearance, "-ApplePersistenceIgnoreState", "YES"]

    var app = launch(settings.merging(["BOTGE_UI_TEST_SIGNED_OUT": "1"]) { $1 }, arguments)
    XCTAssertTrue(app.buttons["login.discord"].waitForExistence(timeout: FixtureApp.timeout))
    capture(app.windows.firstMatch, "\(prefix)-01-login")

    app = launch(
      settings.merging(["BOTGE_UI_TEST_APP_LOCK": "1", "BOTGE_UI_TEST_UNLOCK": "refuse"]) { $1 },
      arguments
    )
    XCTAssertTrue(app.buttons["lock.unlock"].waitForExistence(timeout: FixtureApp.timeout))
    capture(app.windows.firstMatch, "\(prefix)-02-app-lock")

    app = launch(settings, arguments)
    let server = app.buttons["server.\(FixtureApp.server)"]
    XCTAssertTrue(server.waitForExistence(timeout: FixtureApp.timeout))
    capture(app.windows.firstMatch, "\(prefix)-03-server-picker")
    server.click()
    XCTAssertTrue(app.buttons["emote.Kappa"].waitForExistence(timeout: FixtureApp.timeout))
    capture(app.windows.firstMatch, "\(prefix)-04-emotes")
    emotes(app, prefix)
    guess(app, prefix)
    serverSettings(app, prefix)
    settingsWindow(app, prefix)

    app = launch(settings, arguments)
    XCTAssertTrue(app.buttons["server.\(FixtureApp.server)"]
      .waitForExistence(timeout: FixtureApp.timeout))
    app.buttons["server.\(FixtureApp.server)"].click()
    rolePicker(app, prefix)
  }

  /// Captures the Emotes sources and sheets.
  @MainActor
  private func emotes(_ app: XCUIApplication, _ prefix: String) {
    app.buttons["emote.peepoHey"].click()
    let popover = app.popovers.firstMatch
    XCTAssertTrue(popover.waitForExistence(timeout: FixtureApp.timeout))
    // The window shot shows the popover beside its tile.
    capture(app.windows.firstMatch, "\(prefix)-05-emote-preview")
    app.typeKey(.escape, modifierFlags: [])
    XCTAssertTrue(popover.waitForNonExistence(timeout: FixtureApp.timeout))
    let sheet = app.sheets.firstMatch
    app.buttons["emotes.compose"].firstMatch.click()
    XCTAssertTrue(sheet.waitForExistence(timeout: FixtureApp.timeout))
    capture(sheet, "\(prefix)-06-composer")
    app.typeKey(.return, modifierFlags: [])
    XCTAssertTrue(sheet.waitForNonExistence(timeout: FixtureApp.timeout))
    FixtureApp.element("emotes.source", in: app).descendants(matching: .any)["Trending"]
      .firstMatch
      .click()
    XCTAssertTrue(app.buttons["emote.catJAM"].waitForExistence(timeout: FixtureApp.timeout))
    capture(app.windows.firstMatch, "\(prefix)-07-trending")
  }

  /// Captures the Guess start, room, round and final screens.
  @MainActor
  private func guess(_ app: XCUIApplication, _ prefix: String) {
    app.typeKey("2", modifierFlags: .command)
    let create = app.buttons["guess.create"]
    XCTAssertTrue(create.waitForExistence(timeout: FixtureApp.timeout))
    capture(app.windows.firstMatch, "\(prefix)-08-guess-start")
    create.click()
    let start = app.buttons["guess.start"]
    XCTAssertTrue(start.waitForExistence(timeout: FixtureApp.timeout))
    capture(app.windows.firstMatch, "\(prefix)-09-guess-room")
    start.click()
    XCTAssertTrue(app.staticTexts["guess.hint"].waitForExistence(timeout: FixtureApp.timeout))
    app.typeText("dogJAM\n")
    capture(app.windows.firstMatch, "\(prefix)-10-guess-round")
    app.typeText("catJAM\n")
    XCTAssertTrue(start.waitForExistence(timeout: FixtureApp.timeout))
    capture(app.windows.firstMatch, "\(prefix)-11-guess-final")
  }

  /// Captures the Server section and catalog history.
  @MainActor
  private func serverSettings(_ app: XCUIApplication, _ prefix: String) {
    app.typeKey("3", modifierFlags: .command)
    let history = FixtureApp.element("server.catalog-history", in: app)
    XCTAssertTrue(history.waitForExistence(timeout: FixtureApp.timeout))
    capture(app.windows.firstMatch, "\(prefix)-12-server")
    history.click()
    XCTAssertTrue(FixtureApp.element("history.refresh", in: app)
      .waitForExistence(timeout: FixtureApp.timeout))
    capture(app.windows.firstMatch, "\(prefix)-14-catalog-history")
  }

  /// Captures the role picker in a fresh window.
  @MainActor
  private func rolePicker(_ app: XCUIApplication, _ prefix: String) {
    app.typeKey("3", modifierFlags: .command)
    let roles = FixtureApp.element("server.managers.roles", in: app)
    XCTAssertTrue(roles.waitForExistence(timeout: FixtureApp.timeout))
    roles.click()
    XCTAssertTrue(FixtureApp.element("role.300000000000000001", in: app)
      .waitForExistence(timeout: FixtureApp.timeout))
    capture(app.windows.firstMatch, "\(prefix)-13-role-picker")
  }

  /// Captures the Settings window, About and a legal document.
  @MainActor
  private func settingsWindow(_ app: XCUIApplication, _ prefix: String) {
    app.typeKey(",", modifierFlags: .command)
    let logout = app.buttons["settings.logout"]
    XCTAssertTrue(logout.waitForExistence(timeout: FixtureApp.timeout))
    let window = app.windows.containing(.button, identifier: "settings.logout").firstMatch
    capture(window, "\(prefix)-15-settings")
    app.buttons["About & Legal"].firstMatch.click()
    let terms = app.buttons["Terms of Service"].firstMatch
    XCTAssertTrue(terms.waitForExistence(timeout: FixtureApp.timeout))
    capture(
      app.windows.containing(.button, identifier: "Terms of Service").firstMatch,
      "\(prefix)-16-about"
    )
    terms.click()
    XCTAssertTrue(terms.waitForNonExistence(timeout: FixtureApp.timeout))
    capture(app.windows.firstMatch, "\(prefix)-17-terms")
  }

  /// Launches with fixtures, `environment` and `arguments`.
  @MainActor
  private func launch(_ environment: [String: String], _ arguments: [String]) -> XCUIApplication {
    let app = XCUIApplication()
    app.launchArguments = arguments
    app.launchEnvironment = environment
    app.launchEnvironment["BOTGE_UI_TEST"] = "1"
    app.launch()
    app.activate()
    return app
  }

  /// Attaches a screenshot of `element`, kept even when the test passes.
  @MainActor
  private func capture(_ element: XCUIElement, _ name: String) {
    // Lets transitions finish, so the screenshot shows the settled screen.
    Thread.sleep(forTimeInterval: 0.6)
    let attachment = XCTAttachment(screenshot: element.screenshot())
    attachment.name = name
    attachment.lifetime = .keepAlways
    add(attachment)
  }
}
