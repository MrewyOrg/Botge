import CoreGraphics

extension Metrics {
  /// The main window's width when it first opens.
  static let windowWidth: CGFloat = 1_100
  /// The main window's height when it first opens.
  static let windowHeight: CGFloat = 760
  /// The narrowest the main window gets, with the sidebar and a few emote columns.
  static let windowMinWidth: CGFloat = 720
  /// The shortest the main window gets.
  static let windowMinHeight: CGFloat = 480
  /// The narrowest a sheet gets.
  static let sheetMinWidth: CGFloat = 420
  /// A sheet's usual width.
  static let sheetIdealWidth: CGFloat = 480
  /// The shortest a sheet gets.
  static let sheetMinHeight: CGFloat = 480
  /// A sheet's usual height.
  static let sheetIdealHeight: CGFloat = 600
  /// The emote preview popover's width.
  static let previewWidth: CGFloat = 340
  /// The emote preview popover's height.
  static let previewHeight: CGFloat = 420
  /// The Settings window's width.
  static let settingsWidth: CGFloat = 520
  /// The Settings window's height.
  static let settingsHeight: CGFloat = 620
}
