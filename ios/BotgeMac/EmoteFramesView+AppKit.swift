import AppKit
import SwiftUI

extension EmoteFramesView: NSViewRepresentable {
  /// Creates a layer-hosting view whose layer shows the frames.
  ///
  /// - Parameter context: The representable context.
  /// - Returns: The view.
  func makeNSView(context _: Context) -> NSView {
    let view = FramesHostView()
    // Setting the layer first makes the view layer-hosting, so AppKit never redraws its contents.
    view.layer = CALayer()
    view.wantsLayer = true
    return view
  }

  /// Applies the current image and playback setting.
  ///
  /// - Parameters:
  ///   - nsView: The view from ``makeNSView(context:)``.
  ///   - context: The representable context.
  func updateNSView(_ nsView: NSView, context _: Context) {
    if let layer = nsView.layer {
      Self.show(image, animates: animates, in: layer)
    }
  }
}
