import AppKit
import XCTest

final class NavigationUITests: XCTestCase {
  deinit {
    // XCTest owns the test case lifecycle; nothing to release.
  }

  @MainActor
  func testSidebarOpensEachSection() {
    let app = FixtureApp.launchWithServer()
    FixtureApp.element("sidebar.guess", in: app).click()
    XCTAssertTrue(app.buttons["guess.create"].waitForExistence(timeout: FixtureApp.timeout))
    FixtureApp.element("sidebar.server", in: app).click()
    XCTAssertTrue(app.descendants(matching: .any)["server.voice.channel"]
      .firstMatch
      .waitForExistence(timeout: FixtureApp.timeout))
    FixtureApp.element("sidebar.emotes", in: app).click()
    XCTAssertTrue(app.buttons["emote.Kappa"].waitForExistence(timeout: FixtureApp.timeout))
  }

  @MainActor
  func testCommandDigitsSwitchSections() {
    let app = FixtureApp.launchWithServer()
    app.typeKey("2", modifierFlags: .command)
    XCTAssertTrue(app.buttons["guess.create"].waitForExistence(timeout: FixtureApp.timeout))
    app.typeKey("3", modifierFlags: .command)
    XCTAssertTrue(app.descendants(matching: .any)["server.voice.channel"]
      .firstMatch
      .waitForExistence(timeout: FixtureApp.timeout))
    app.typeKey("1", modifierFlags: .command)
    XCTAssertTrue(app.buttons["emote.Kappa"].waitForExistence(timeout: FixtureApp.timeout))
  }

  @MainActor
  func testFindFocusesTheEmoteSearchFromAnotherSection() {
    let app = FixtureApp.launchWithServer()
    app.typeKey("3", modifierFlags: .command)
    XCTAssertTrue(app.descendants(matching: .any)["server.voice.channel"]
      .firstMatch
      .waitForExistence(timeout: FixtureApp.timeout))
    app.typeKey("f", modifierFlags: .command)
    let search = app.searchFields.firstMatch
    XCTAssertTrue(search.waitForExistence(timeout: FixtureApp.timeout))
    let focused = NSPredicate(format: "hasKeyboardFocus == true")
    expectation(for: focused, evaluatedWith: search)
    waitForExpectations(timeout: FixtureApp.timeout)
    app.typeText("Kap")
    XCTAssertTrue(app.buttons["emote.Kappa"].waitForExistence(timeout: FixtureApp.timeout))
    XCTAssertFalse(app.buttons["emote.peepoHey"].exists)
  }

  @MainActor
  func testRefreshReloadsTheEmotes() {
    let app = FixtureApp.launchWithServer()
    let refresh = app.menuBars.menuItems["Refresh"]
    XCTAssertTrue(refresh.exists)
    XCTAssertTrue(refresh.isEnabled)
    app.typeKey("r", modifierFlags: .command)
    XCTAssertTrue(app.buttons["emote.Kappa"].waitForExistence(timeout: FixtureApp.timeout))
    XCTAssertTrue(app.buttons["emote.peepoHey"].exists)
  }

  @MainActor
  func testCopyEmoteNameCopiesThePreviewedEmote() {
    let app = FixtureApp.launchWithServer()
    app.buttons["emote.peepoHey"].click()
    XCTAssertTrue(app.popovers.firstMatch.waitForExistence(timeout: FixtureApp.timeout))
    XCTAssertTrue(app.buttons["Copy Name"].waitForExistence(timeout: FixtureApp.timeout))
    let pasteboard = NSPasteboard.general
    let prior = pasteboard.string(forType: .string)
    defer {
      pasteboard.clearContents()
      if let prior {
        pasteboard.setString(prior, forType: .string)
      }
    }
    pasteboard.clearContents()
    app.typeKey("c", modifierFlags: [.command, .shift])
    let copied = NSPredicate { _, _ in pasteboard.string(forType: .string) == "peepoHey" }
    expectation(for: copied, evaluatedWith: nil)
    waitForExpectations(timeout: FixtureApp.timeout)
  }

  @MainActor
  func testCommandCommaOpensSettings() {
    let app = FixtureApp.launchWithServer()
    app.typeKey(",", modifierFlags: .command)
    XCTAssertTrue(app.buttons["settings.logout"].waitForExistence(timeout: FixtureApp.timeout))
  }

  @MainActor
  func testServerMenusSwitchServers() {
    let app = FixtureApp.launchWithServer()
    app.typeKey("3", modifierFlags: .command)
    let switcher = FixtureApp.element("servers.switch", in: app)
    XCTAssertTrue(switcher.waitForExistence(timeout: FixtureApp.timeout))
    switcher.click()
    app.menuItems["Second Server"].firstMatch.click()
    XCTAssertTrue(app.staticTexts[
      "Only server administrators can change Botge's voice settings and emote sources."
    ]
    .waitForExistence(timeout: FixtureApp.timeout))
    let emotesMenu = app.menuBars.menuBarItems["Emotes"]
    emotesMenu.click()
    let serverMenu = emotesMenu.menuItems["Server"]
    serverMenu.click()
    serverMenu.menuItems["Fixture Server"].click()
    XCTAssertTrue(app.descendants(matching: .any)["server.voice.channel"]
      .firstMatch
      .waitForExistence(timeout: FixtureApp.timeout))
  }
}
