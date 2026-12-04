#if canImport(UIKit)
import UIKit
#elseif canImport(AppKit)
import AppKit
#endif

/// Plain text on a system pasteboard: `UIPasteboard` on iOS and `NSPasteboard` on macOS.
///
/// Views copy through ``general``; tests use a ``named(_:)`` pasteboard so they never replace what
/// the user copied.
@MainActor
public struct TextPasteboard {
  /// The pasteboard the user copies and pastes with.
  public static var general: Self {
    .init(pasteboard: .general)
  }

  #if canImport(UIKit)
  /// The platform pasteboard.
  private let pasteboard: UIPasteboard
  #elseif canImport(AppKit)
  /// The platform pasteboard.
  private let pasteboard: NSPasteboard
  #endif

  /// The text on the pasteboard, or `nil` when it holds none.
  public var text: String? {
    #if canImport(UIKit)
    pasteboard.string
    #elseif canImport(AppKit)
    pasteboard.string(forType: .string)
    #endif
  }

  /// A private pasteboard that only callers using the same name see.
  ///
  /// - Parameter name: A unique name, such as one made from a UUID.
  /// - Returns: The named pasteboard, created when it does not exist yet, or `nil` when the system
  ///   cannot create it.
  public static func named(_ name: String) -> Self? {
    #if canImport(UIKit)
    UIPasteboard(name: UIPasteboard.Name(name), create: true).map(Self.init(pasteboard:))
    #elseif canImport(AppKit)
    .init(pasteboard: NSPasteboard(name: NSPasteboard.Name(name)))
    #endif
  }

  /// Replaces the pasteboard's contents with `text`.
  ///
  /// - Parameter text: The text to copy.
  public func copy(_ text: String) {
    #if canImport(UIKit)
    pasteboard.string = text
    #elseif canImport(AppKit)
    pasteboard.clearContents()
    pasteboard.setString(text, forType: .string)
    #endif
  }

  /// Deletes a ``named(_:)`` pasteboard and its contents.
  public func release() {
    #if canImport(UIKit)
    UIPasteboard.remove(withName: pasteboard.name)
    #elseif canImport(AppKit)
    pasteboard.releaseGlobally()
    #endif
  }
}
