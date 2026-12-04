import SwiftUI

extension AppSection {
  /// The sections in the sidebar; Settings opens in its own window instead.
  static let sidebar: [Self] = [.emotes, .guess, .server]

  /// The tab or sidebar title.
  var title: LocalizedStringResource {
    switch self {
    case .emotes:
      "Emotes"

    case .guess:
      "Guess"

    case .server:
      "Server"

    case .settings:
      "Settings"
    }
  }

  /// The SF Symbol for the tab or sidebar row.
  var systemImage: String {
    switch self {
    case .emotes:
      "face.smiling"

    case .guess:
      "gamecontroller"

    case .server:
      "server.rack"

    case .settings:
      "gearshape"
    }
  }
}
