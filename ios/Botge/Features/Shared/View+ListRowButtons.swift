import SwiftUI

extension View {
  /// Draws buttons in list rows as plain rows on macOS, where a list otherwise draws them as
  /// push buttons; iOS lists already draw rows.
  ///
  /// - Returns: The view with its buttons styled for list rows.
  func listRowButtons() -> some View {
    #if os(macOS)
    buttonStyle(ListRowButtonStyle())
    #else
    self
    #endif
  }
}
