import SwiftUI

/// Draws a button in a list row as the row itself: full width, any height, dimmed while pressed
/// or disabled. AppKit's own button styles give list rows a push-button height that cuts off
/// labels with a second line.
struct ListRowButtonStyle: ButtonStyle {
  /// The styled row, which reads whether the button is enabled.
  private struct Row: View {
    /// The button's label and pressed state.
    let configuration: Configuration
    /// Whether the button is enabled.
    @Environment(\.isEnabled) private var isEnabled

    var body: some View {
      configuration.label
        // A Mac list otherwise squeezes a multi-line label to one row height.
        .fixedSize(horizontal: false, vertical: true)
        .frame(maxWidth: .infinity, alignment: .leading)
        .contentShape(.rect)
        .opacity(configuration.isPressed || !isEnabled ? ListRowButtonStyle.dimmed : 1)
    }
  }

  /// Opacity of a pressed or disabled row.
  private static let dimmed = 0.5

  func makeBody(configuration: Configuration) -> some View {
    Row(configuration: configuration)
  }
}
