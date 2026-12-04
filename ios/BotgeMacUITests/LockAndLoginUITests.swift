import XCTest

final class LockAndLoginUITests: XCTestCase {
  deinit {
    // XCTest owns the test case lifecycle; nothing to release.
  }

  @MainActor
  func testAppLockStaysLockedWhileUnlockingFails() {
    let app: XCUIApplication = FixtureApp.launch([
      "BOTGE_UI_TEST_APP_LOCK": "1",
      "BOTGE_UI_TEST_UNLOCK": "refuse"
    ])
    let unlock = app.buttons["lock.unlock"]
    XCTAssertTrue(unlock.waitForExistence(timeout: FixtureApp.timeout))
    unlock.click()
    // The refused prompt leaves the lock screen up.
    XCTAssertFalse(unlock.waitForNonExistence(timeout: 2))
  }

  @MainActor
  func testAppLockUnlocksAfterAFailedPrompt() {
    let app: XCUIApplication = FixtureApp.launch([
      "BOTGE_UI_TEST_APP_LOCK": "1",
      "BOTGE_UI_TEST_UNLOCK": "refuse-once"
    ])
    let unlock = app.buttons["lock.unlock"]
    XCTAssertTrue(unlock.waitForExistence(timeout: FixtureApp.timeout))
    // The first prompt, on activation or on this click, is refused; the next one unlocks.
    unlock.click()
    if !unlock.waitForNonExistence(timeout: 2) {
      unlock.click()
    }
    XCTAssertTrue(unlock.waitForNonExistence(timeout: FixtureApp.timeout))
    XCTAssertTrue(app.buttons["server.\(FixtureApp.server)"]
      .waitForExistence(timeout: FixtureApp.timeout))
  }

  @MainActor
  func testLoginOpensTheMainWindowAndLogoutReturns() {
    let app: XCUIApplication = FixtureApp.launch([
      "BOTGE_UI_TEST_SIGNED_OUT": "1",
      "BOTGE_UI_TEST_LOGIN": "approve"
    ])
    let login = app.buttons["login.discord"]
    XCTAssertTrue(login.waitForExistence(timeout: FixtureApp.timeout))
    login.click()
    XCTAssertTrue(app.buttons["server.\(FixtureApp.server)"]
      .waitForExistence(timeout: FixtureApp.timeout))
    app.typeKey(",", modifierFlags: .command)
    let logout = app.buttons["settings.logout"]
    XCTAssertTrue(logout.waitForExistence(timeout: FixtureApp.timeout))
    logout.click()
    let confirm = app.buttons["Log Out"]
    XCTAssertTrue(confirm.waitForExistence(timeout: FixtureApp.timeout))
    confirm.click()
    XCTAssertTrue(login.waitForExistence(timeout: FixtureApp.timeout))
  }

  @MainActor
  func testCancellingTheLoginShowsNoError() {
    let app: XCUIApplication = FixtureApp.launch([
      "BOTGE_UI_TEST_SIGNED_OUT": "1",
      "BOTGE_UI_TEST_LOGIN": "cancel"
    ])
    let login = app.buttons["login.discord"]
    XCTAssertTrue(login.waitForExistence(timeout: FixtureApp.timeout))
    login.click()
    XCTAssertTrue(login.waitForExistence(timeout: FixtureApp.timeout))
    XCTAssertFalse(app.staticTexts["login.error"].exists)
  }
}
