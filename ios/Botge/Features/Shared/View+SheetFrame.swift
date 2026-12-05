import SwiftUI

extension View {
  /// Gives a sheet a usable size on macOS, where sheets otherwise shrink to their content's
  /// smallest size; iOS sizes sheets itself.
  ///
  /// - Returns: The sheet content.
  func sheetFrame() -> some View {
    #if os(macOS)
    frame(
      minWidth: Metrics.sheetMinWidth,
      idealWidth: Metrics.sheetIdealWidth,
      minHeight: Metrics.sheetMinHeight,
      idealHeight: Metrics.sheetIdealHeight
    )
    #else
    self
    #endif
  }
}
