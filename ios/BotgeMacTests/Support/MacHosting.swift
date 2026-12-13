@testable import Botge
import AppKit
import SwiftUI
import Testing

/// Shows views in a real Mac window and attaches what they draw to the test results, so their
/// tasks, state and layout run and the screens can be reviewed.
enum MacHosting {
  /// The main window's size when it first opens.
  static let windowSize: CGSize = .init(width: Metrics.windowWidth, height: Metrics.windowHeight)
  /// How long a view stays on screen before it is drawn.
  private static let settle: Duration = .milliseconds(settleMilliseconds)
  /// ``settle`` in milliseconds.
  private static let settleMilliseconds = 150

  /// Shows `view` with `model` in its environment at default size and appearance.
  ///
  /// - Parameters:
  ///   - view: The view to show.
  ///   - model: The app model the view reads.
  ///   - name: The attachment's file name, without extension.
  /// - Returns: The PNG, or `nil` when the window drew nothing.
  @discardableResult
  static func snapshot(_ view: some View, model: AppModel, name: String) async -> Data? {
    await capture(view, model: model, name: name, spec: (windowSize, .aqua)) {
      // No interaction requested.
    }
  }

  /// Shows `view` with `model` in its environment at `size` in light appearance.
  ///
  /// - Parameters:
  ///   - view: The view to show.
  ///   - model: The app model the view reads.
  ///   - name: The attachment's file name, without extension.
  ///   - size: The window's content size.
  /// - Returns: The PNG, or `nil` when the window drew nothing.
  @discardableResult
  static func snapshot(
    _ view: some View,
    model: AppModel,
    name: String,
    size: CGSize
  )
    async -> Data?
  {
    await capture(view, model: model, name: name, spec: (size, .aqua)) {
      // No interaction requested.
    }
  }

  /// Shows `view` with `model` in its environment in `appearance` at the default window size.
  ///
  /// - Parameters:
  ///   - view: The view to show.
  ///   - model: The app model the view reads.
  ///   - name: The attachment's file name, without extension.
  ///   - appearance: Light (`aqua`) or dark (`darkAqua`).
  /// - Returns: The PNG, or `nil` when the window drew nothing.
  @discardableResult
  static func snapshot(
    _ view: some View,
    model: AppModel,
    name: String,
    appearance: NSAppearance.Name
  )
    async -> Data?
  {
    await capture(view, model: model, name: name, spec: (windowSize, appearance)) {
      // No interaction requested.
    }
  }

  /// Shows `view` with `model` in its environment while `interact` runs, then captures a PNG.
  ///
  /// - Parameters:
  ///   - view: The view to show.
  ///   - model: The app model the view reads.
  ///   - name: The attachment's file name, without extension.
  ///   - interact: Called while the view is on screen, before it is drawn.
  /// - Returns: The PNG, or `nil` when the window drew nothing.
  @discardableResult
  static func snapshot(
    _ view: some View,
    model: AppModel,
    name: String,
    interact: () async -> Void
  )
    async -> Data?
  {
    await capture(
      view,
      model: model,
      name: name,
      spec: (windowSize, .aqua),
      interact: interact
    )
  }

  /// Shows `view` with `model` in its environment, then attaches the window's content as a PNG.
  ///
  /// - Parameters:
  ///   - view: The view to show.
  ///   - model: The app model the view reads.
  ///   - name: The attachment's file name, without extension.
  ///   - spec: The window's size and appearance.
  ///   - interact: Called while the view is on screen, before it is drawn.
  /// - Returns: The PNG, or `nil` when the window drew nothing.
  private static func capture(
    _ view: some View,
    model: AppModel,
    name: String,
    spec: (size: CGSize, appearance: NSAppearance.Name),
    interact: () async -> Void
  )
    async -> Data?
  {
    // The same form style as the app's scenes.
    let hosting = NSHostingView(rootView: view.environment(model).formStyle(.grouped))
    let window = NSWindow(
      contentRect: CGRect(origin: .zero, size: spec.size),
      styleMask: [.titled, .closable, .resizable, .fullSizeContentView],
      backing: .buffered,
      defer: false
    )
    window.isReleasedWhenClosed = false
    window.appearance = NSAppearance(named: spec.appearance)
    window.contentView = hosting
    window.orderFront(nil)
    try? await Task.sleep(for: settle)
    await interact()
    // The frame view also draws the title bar and toolbar around the content.
    let frame = hosting.superview ?? hosting
    let png = frame.bitmapImageRepForCachingDisplay(in: frame.bounds).flatMap { bitmap in
      frame.cacheDisplay(in: frame.bounds, to: bitmap)
      return bitmap.representation(using: .png, properties: [:])
    }
    window.orderOut(nil)
    window.contentView = nil
    if let png {
      Attachment.record(png, named: "\(name).png")
    }
    return png
  }
}
