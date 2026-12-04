import SwiftUI

/// How a text field capitalizes typing; macOS keyboards never capitalize on their own.
enum TextCapitalization {
  /// Capitalizes every letter.
  case characters
  /// Leaves typing as it is.
  case never
}

extension View {
  /// Sets the software keyboard's capitalization on iOS; macOS ignores it.
  ///
  /// - Parameter capitalization: How to capitalize typing.
  /// - Returns: The view with the capitalization applied.
  @ViewBuilder
  func textCapitalization(_ capitalization: TextCapitalization) -> some View {
    #if os(iOS)
    switch capitalization {
    case .characters:
      textInputAutocapitalization(.characters)

    case .never:
      textInputAutocapitalization(.never)
    }
    #else
    self
    #endif
  }
}
