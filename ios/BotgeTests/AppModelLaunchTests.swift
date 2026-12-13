@testable import Botge
import BotgeKit
import Foundation
import Testing

struct AppModelLaunchTests {
  @Test
  func `the live model reads the bundle outside UI tests`() async {
    await SharedDefaultsGate.withLock {
      let priorDefaultGuild = UserDefaults.standard.object(forKey: PreferenceKey.defaultGuildID)
      let priorAppLock = UserDefaults.standard.object(forKey: PreferenceKey.appLock)
      defer {
        UserDefaults.standard.set(priorDefaultGuild, forKey: PreferenceKey.defaultGuildID)
        UserDefaults.standard.set(priorAppLock, forKey: PreferenceKey.appLock)
      }

      let fixture = AppModel.makeLive(environment: ["BOTGE_UI_TEST": "1"])
      #expect(fixture.api != nil)
      let live = AppModel.makeLive(environment: [:])
      #expect(live.urlCache.diskCapacity > 0)
    }
  }
}
