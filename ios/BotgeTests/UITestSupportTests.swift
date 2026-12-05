@testable import Botge
import BotgeKit
import Foundation
import SwiftUI
import Testing
import ViewInspector

struct UITestSupportTests {
  @Test
  func `the unlock stand-in follows its mode and is off outside UI tests`() async {
    #expect(UITestSupport.ownerAuthentication(in: [:]) == nil)
    #expect(UITestSupport.ownerAuthentication(in: ["BOTGE_UI_TEST": "1"]) == nil)
    let fixture = ["BOTGE_UI_TEST": "1", "BOTGE_UI_TEST_UNLOCK": "approve"]
    let approving = UITestSupport.ownerAuthentication(in: fixture)
    #expect(approving?.method() == UnlockMethod(name: "Touch ID", symbol: "touchid"))
    #expect(approving?.isAvailable() == true)
    #expect(await approving?.authenticate("Unlock") == true)
    var refusing = fixture
    refusing["BOTGE_UI_TEST_UNLOCK"] = "refuse"
    let refused = UITestSupport.ownerAuthentication(in: refusing)
    #expect(await refused?.authenticate("Unlock") == false)
    #expect(await refused?.authenticate("Unlock") == false)
    refusing["BOTGE_UI_TEST_UNLOCK"] = "refuse-once"
    let once = UITestSupport.ownerAuthentication(in: refusing)
    #expect(await once?.authenticate("Unlock") == false)
    #expect(await once?.authenticate("Unlock") == true)
  }

  @Test
  func `the login stand-in returns the state or cancels`() async throws {
    #expect(UITestSupport.loginAuthenticator(in: ["BOTGE_UI_TEST_LOGIN": "approve"]) == nil)
    let approve = try #require(UITestSupport.loginAuthenticator(in: [
      "BOTGE_UI_TEST": "1",
      "BOTGE_UI_TEST_LOGIN": "approve"
    ]))
    let request = try #require(URL(string: "https://discord.com/oauth2/authorize?state=s1"))
    let callback = try await approve(request, "discord-1")
    #expect(callback.absoluteString == "discord-1:/authorize/callback?code=botge-ui-test&state=s1")
    let cancel = try #require(UITestSupport.loginAuthenticator(in: [
      "BOTGE_UI_TEST": "1",
      "BOTGE_UI_TEST_LOGIN": "cancel"
    ]))
    await #expect(throws: (any Error).self) { try await cancel(request, "discord-1") }
  }

  @Test
  func `the login button uses the stand-in and signs in offline`() async throws {
    let app = Fixtures.model(signedIn: false)
    await app.restore()
    let approve = try #require(UITestSupport.loginAuthenticator(in: [
      "BOTGE_UI_TEST": "1",
      "BOTGE_UI_TEST_LOGIN": "approve"
    ]))
    let login = LoginView().environment(app).environment(\.loginAuthenticator, approve)
    try login.inspect().find(ViewType.Button.self).tap()
    await Fixtures.wait { app.phase == .signedIn }
    #expect(app.phase == .signedIn)
  }

  @Test
  func `fixture overrides keep the device prompt outside UI tests`() throws {
    let view = Text("Botge").fixtureOverrides()
    #expect(throws: Never.self) { try view.inspect().find(text: "Botge") }
  }
}
