import XCTest

final class GuessMacUITests: XCTestCase {
  deinit {
    // XCTest owns the test case lifecycle; nothing to release.
  }

  @MainActor
  func testTheGuessFieldIsFocusedAndStopsAtTheHintLength() {
    let app: XCUIApplication = FixtureApp.launchWithServer()
    app.typeKey("2", modifierFlags: .command)
    let create = app.buttons["guess.create"]
    XCTAssertTrue(create.waitForExistence(timeout: FixtureApp.timeout))
    create.click()
    let start = app.buttons["guess.start"]
    XCTAssertTrue(start.waitForExistence(timeout: FixtureApp.timeout))
    start.click()
    XCTAssertTrue(app.staticTexts["guess.hint"].waitForExistence(timeout: FixtureApp.timeout))
    let field = app.textFields["guess.field"]
    XCTAssertTrue(field.waitForExistence(timeout: FixtureApp.timeout))
    let focused = NSPredicate(format: "hasKeyboardFocus == true")
    expectation(for: focused, evaluatedWith: field)
    waitForExpectations(timeout: FixtureApp.timeout)
    // The fixture hint "c_t_A_" has six letters.
    app.typeText("catJAMxyz")
    XCTAssertEqual(field.value as? String, "catJAM")
  }
}
