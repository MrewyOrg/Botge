import AppKit

/// A view that lets clicks reach the tile's button beneath it.
final class FramesHostView: NSView {
  deinit {
    // The layer goes with the view.
  }

  /// Never takes clicks.
  ///
  /// - Parameter _: The click location.
  /// - Returns: `nil`, so the click passes through.
  override func hitTest(_: NSPoint) -> NSView? {
    nil
  }
}
