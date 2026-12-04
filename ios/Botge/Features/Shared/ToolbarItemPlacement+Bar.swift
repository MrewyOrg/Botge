import SwiftUI

extension ToolbarItemPlacement {
  /// The navigation bar's leading edge on iOS; the window toolbar's navigation area on macOS.
  static var barLeading: Self {
    #if os(iOS)
    .topBarLeading
    #else
    .navigation
    #endif
  }

  /// The navigation bar's trailing edge on iOS; the window toolbar's primary area on macOS.
  static var barTrailing: Self {
    #if os(iOS)
    .topBarTrailing
    #else
    .primaryAction
    #endif
  }
}
