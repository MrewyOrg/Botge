import CoreGraphics
import Foundation

extension Metrics {
  /// The main window's first size: `BOTGE_UI_TEST_WINDOW` (such as `1440x900`) in debug UI
  /// tests, so screenshots cover small and large windows; otherwise the usual size.
  static var initialWindowSize: CGSize {
    #if DEBUG
    let environment = ProcessInfo.processInfo.environment
    let sides = environment["BOTGE_UI_TEST_WINDOW"]?.split(separator: "x").compactMap { Double($0) }
    if environment["BOTGE_UI_TEST"] == "1", let width = sides?.first, let height = sides?.last {
      return CGSize(width: width, height: height)
    }
    #endif
    return CGSize(width: windowWidth, height: windowHeight)
  }
}
