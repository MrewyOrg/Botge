import XCTest

final class EmotesMacUITests: XCTestCase {
  deinit {
    // XCTest owns the test case lifecycle; nothing to release.
  }

  @MainActor
  func testThePreviewShowsItsActionsAndEscapeClosesIt() {
    let app: XCUIApplication = FixtureApp.launchWithServer()
    app.buttons["emote.peepoHey"].click()
    let popover = app.popovers.firstMatch
    XCTAssertTrue(popover.waitForExistence(timeout: FixtureApp.timeout))
    XCTAssertTrue(app.buttons["Copy Name"].waitForExistence(timeout: FixtureApp.timeout))
    XCTAssertTrue(app.buttons["Copy Name"].isHittable)
    XCTAssertGreaterThanOrEqual(popover.frame.height, 400)
    XCTAssertGreaterThanOrEqual(popover.frame.width, 300)
    app.typeKey(.escape, modifierFlags: [])
    XCTAssertTrue(popover.waitForNonExistence(timeout: FixtureApp.timeout))
  }

  @MainActor
  func testThePreviewClosesFromItsCloseButton() {
    let app: XCUIApplication = FixtureApp.launchWithServer()
    app.buttons["emote.Kappa"].click()
    let close = app.buttons["preview.close"]
    XCTAssertTrue(close.waitForExistence(timeout: FixtureApp.timeout))
    close.click()
    XCTAssertTrue(app.popovers.firstMatch.waitForNonExistence(timeout: FixtureApp.timeout))
  }

  @MainActor
  func testClickingOutsideThePreviewClosesIt() {
    let app: XCUIApplication = FixtureApp.launchWithServer()
    app.buttons["emote.peepoHey"].click()
    let popover = app.popovers.firstMatch
    XCTAssertTrue(popover.waitForExistence(timeout: FixtureApp.timeout))
    // An empty spot of the grid, away from the popover and the tiles.
    app.windows.firstMatch.coordinate(withNormalizedOffset: CGVector(dx: 0.9, dy: 0.9)).click()
    XCTAssertTrue(popover.waitForNonExistence(timeout: FixtureApp.timeout))
  }

  @MainActor
  func testScrollingTrendingLoadsTheNextPage() {
    let app: XCUIApplication = FixtureApp.launchWithServer()
    FixtureApp.element("emotes.source", in: app).descendants(matching: .any)["Trending"]
      .firstMatch
      .click()
    XCTAssertTrue(app.buttons["emote.catJAM"].waitForExistence(timeout: FixtureApp.timeout))
    let nextPage = app.buttons["emote.fixture60"]
    for _ in 0 ..< 12 where !nextPage.exists {
      app.buttons["emote.catJAM"].scroll(byDeltaX: 0, deltaY: -2_000)
    }
    XCTAssertTrue(nextPage.waitForExistence(timeout: FixtureApp.timeout))
  }
}
